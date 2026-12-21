// Run the trace module compiler in an isolated Wasm process.
import {readFile,writeFile} from 'node:fs/promises';
import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {gunzipSync} from 'node:zlib';
import {compileFunction} from 'node:vm';
import {createRequire} from 'node:module';

const assets=fileURLToPath(new URL('../assets/',import.meta.url));

async function compileModule(scratch, name) {
  const glue = join(scratch, 'lean.cjs');
  const input = await readFile(join(scratch, name + '.lean'), 'utf8');
  const manifest = JSON.parse(await readFile(join(assets, 'core-layer.json'), 'utf8'));
  const runtime = {
    noInitialRun: true, INITIAL_MEMORY: 512 * 1024 * 1024,
    mainScriptUrlOrBlob: glue, locateFile: file => join(scratch, file),
    print: console.log, printErr: message => { if (!String(message).startsWith('[DEBUG:')) console.error(message); },
    preRun: [() => {
      const { FS } = runtime;
      runtime.ENV.LEAN_PATH = '/lib/lean';
      for (const folder of [process.cwd(), '/bin', '/workspace']) FS.mkdirTree(folder);
      for (const pack of manifest.packs) {
        const data = gunzipSync(readFileSync(join(assets, 'core-lib', pack.file)));
        for (const entry of pack.entries) {
          const file = '/lib/lean/' + entry.path;
          FS.mkdirTree(dirname(file));
          FS.writeFile(file, data.subarray(entry.offset, entry.offset + entry.bytes));
        }
      }
      FS.writeFile('/workspace/' + name + '.lean', input);
    }],
    onRuntimeInitialized() {
      setImmediate(async () => {
        try {
          runtime._emscripten_runtime_keepalive_push?.();
          const base = '/workspace/' + name;
          if (runtime.callMain(['-j1', '-R', '/workspace', '-o', base + '.olean', base + '.lean']) !== 0) {
            throw new Error('Lean refused ' + name);
          }
          // Only these exported artifacts are needed at play time.
          for (const suffix of ['.olean', '.ir', '.ir.sig']) {
            await writeFile(join(scratch, name + suffix), runtime.FS.readFile(base + suffix));
          }
          process.exit(0);
        } catch (error) { console.error(error); process.exit(1); }
      });
    },
  };
  const load = compileFunction('Module = configured;\n' + await readFile(glue, 'utf8'),
    ['configured','require','module','__filename','__dirname'], { filename: glue });
  load(runtime, createRequire(glue), { exports: {} }, '/bin/lean.wasm', scratch);
}

await compileModule(process.argv[2],process.argv[3]);
