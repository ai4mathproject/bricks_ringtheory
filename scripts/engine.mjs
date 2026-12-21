// Keep the game buildable from a standalone checkout, including offline.
// Only reviewed engine paths listed in the lock file can be updated here.
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {join,resolve} from 'node:path';

const root=fileURLToPath(new URL('../',import.meta.url));
const lockFile=join(root,'engine-lock.json');
const lock=JSON.parse(readFileSync(lockFile,'utf8'));
const sha=content=>createHash('sha256').update(content).digest('hex');
const paths=Object.keys(lock.files);
for (const name of paths) {
  if (!/^[\w.-]+(?:\/[\w.-]+)*$/u.test(name) || name.split('/').includes('..'))
    throw new Error('Invalid engine path: '+name);
  if (sha(readFileSync(join(root,name)))!==lock.files[name])
    throw new Error('Local changes in '+name+'. Reconcile them with Lean4Bricks before syncing.');
}

const source=process.argv[2];
if (source) {
  const git=(...args)=>execFileSync('git',args,{cwd:resolve(source),maxBuffer:8*1024*1024});
  if (JSON.parse(git('show','HEAD:package.json').toString()).name!=='lean4bricks')
    throw new Error('Expected the lean4bricks repository');
  const revision=git('rev-parse','HEAD').toString().trim();
  const files=paths.map(name=>[name,git('show',revision+':'+name)]);
  for(const [name,content] of files) {
    if (sha(content)===lock.files[name]) continue;
    writeFileSync(join(root,name),content);
    lock.files[name]=sha(content);
    console.log('Updated '+name);
  }
  lock.revision=revision;
  writeFileSync(lockFile,JSON.stringify(lock,null,2)+'\n');
}
console.log('Lean4Bricks '+lock.revision.slice(0,10)+' · '+paths.length+' shared files');
