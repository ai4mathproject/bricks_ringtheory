import { cp, mkdir, mkdtemp, readFile, rename, rm } from 'node:fs/promises';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../', import.meta.url));
const game = root;
const config = JSON.parse(await readFile(join(game, 'game.json'), 'utf8'));
const output = join(game, 'dist');
const temp = await mkdtemp(join(game, '.static-build-'));
const site = join(temp, 'site');
const previous = join(temp, 'previous');

try {
  await mkdir(site);
  const files = ['index.html', 'main.js', 'proof.js', 'author.js', 'author.css', 'coi-serviceworker.js', '_headers', 'LICENSE'];
  const directories = ['ui', 'i18n', 'runtime', 'packs', 'assets'];
  await Promise.all([...files, ...directories].map(name =>
    cp(join(root, name), join(site, name), {recursive:true})));
  await cp(join(game, 'course'), join(site, 'course'), {recursive:true});
  const html = await readFile(join(site, 'index.html'),'utf8');
  if (!html.includes('name="lean4bricks-game" content="' + config.id + '"') ||
      !html.includes('<title>' + config.title + '</title>')) throw new Error('Unexpected game identity');

  // Replace the generated output only after the complete site has been assembled.
  let hadPrevious = true;
  try { await rename(output, previous); }
  catch (error) { if (error.code !== 'ENOENT') throw error; hadPrevious = false; }
  try { await rename(site, output); }
  catch (error) {
    if (hadPrevious) await rename(previous, output);
    throw error;
  }
  console.log('Static game ready in ' + output);
} finally {
  await rm(temp, {recursive:true, force:true});
}
