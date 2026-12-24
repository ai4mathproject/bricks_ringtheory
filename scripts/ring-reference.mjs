// The teacher's handbook and the running game share the same bilingual cards.
import {readFile,writeFile} from 'node:fs/promises';
import {ringLevels} from '../course/ring/index.js';

const file=new URL('../design/ring-reference.md',import.meta.url);
const base='https://ai4mathproject.github.io/bricks_ringtheory/?lang=zh&mode=blocks&level=';
const total=ringLevels.reduce((n,l)=>n+l.priorTheorems.length,0);
const code=String.fromCharCode(96);
const inline=s=>code+s+code;
const cell=s=>s.replaceAll('|','\\|').replaceAll('*','∗').replace(/\s+/gu,' ').trim();
const row=cols=>'| '+cols.map(cell).join(' | ')+' |';
function source(level,r) {
  if(r.origin)return r.origin.slice(5)+' 的结论';
  if(level.theoremHeader.includes('('+r.declaration+')'))return '课本前提';
  if(level.prelude.includes('  '+r.name+' : ') && level.prelude.includes('class CoordinateLaws'))return '坐标运算前提';
  const declarations=(level.prelude||'')+'\n'+level.theoremHeader;
  const names=Array.from(declarations.matchAll(/\b(?:theorem|have)\s+([\p{L}\p{N}_'.]+)/gu),m=>m[1]);
  if(names.includes(r.name))return '已证引理';
  if(r.name.includes('.')||r.name==='eq_self')return 'Lean 基础库';
  throw new Error(level.id+' unclassified '+r.name);
}
const lines=[
  '# Ring Theory 逐关复习表','',
  '共 '+ringLevels.length+' 关，收录 '+total+' 张定理卡。同一条定理在不同关使用时分别列出，点击关卡名即可进入游戏。','',
  '表中“课本前提”和“坐标运算前提”是关卡使用的已知条件。“已证引理”在本关的 Lean 环境中给出了证明。标有关卡号的结论来自前面的数学题，当前关按已知定理引用。逻辑规则和常用运算可直接来自 Lean 基础库。','',
  '各题只采用所需的代数结构和性质。Lean 核验给定条件下的证明。若同名规则出现在不同关，请按当前关的适用条件使用。','',
];
let world;
for(const level of ringLevels){
  if(world!==level.world){
    world=level.world;
    lines.push('## '+level.courseText.zh.worldTitle,'');
  }
  lines.push('### ['+level.id.slice(5)+'　'+level.title+']('+base+level.id+')','');
  for(const d of level.guide.definitions)lines.push('**'+d.label+'**　'+d.signature,'');
  lines.push(level.guide.example,'',...level.intro.split('\n').map(s=>'> '+s).flatMap((s,i)=>i?['>',s]:[s]),'');
  if(!level.priorTheorems.length)continue;
  lines.push('| 定理 | 条件 | 结论 | 理由 | 来源 |','|---|---|---|---|---|');
  for(const r of level.priorTheorems)lines.push(row([r.label+' '+inline(r.name),r.given,r.conclusion,r.description,source(level,r)]));
  lines.push('','<details>','<summary>查看本关的 Lean 公式</summary>','',code.repeat(3)+'lean',
    ...level.priorTheorems.map(r=>r.signature),code.repeat(3),'','</details>','');
}
const markdown=lines.join('\n');
if(process.argv.includes('--check')){
  if(markdown!==await readFile(file,'utf8'))throw new Error('Rebuild the handbook with npm run reference.');
}else await writeFile(file,markdown);
console.log(ringLevels.length+' lessons, '+total+' theorem cards.');
