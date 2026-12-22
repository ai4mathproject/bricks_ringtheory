// Build a teacher-readable list from the very same cards as the toolbox.
import {writeFile} from 'node:fs/promises';
import {ringLevels} from '../course/ring/index.js';

const lines = [
  '# Ring Theory · 逐关定理表','',
  '每行给出积木可选名称、用途和本关的 Lean 形式。带“前提”的条目是局部假设，适用条件见该关变量与题面。其余为逻辑规则或已证明的辅助引理。重复使用的规则在对应关卡重列。','',
  '按题目整理，未指定教材版本或页码。相同名称在不同关卡可能有不同参数。','',
];
for(const level of ringLevels){
  lines.push('## '+level.id.slice(5)+'　'+level.title,'',...level.guide.definitions.map(d=>'**'+d.label+'**　'+d.signature),'',level.guide.example, '',level.intro,'');
  if(!level.priorTheorems.length) continue;
  lines.push('| 来源 | 名称 | 说明 | 形式 |','|---|---|---|---|');
  for(const rule of level.priorTheorems) {
    const source = rule.origin ? rule.origin.slice(5)+' 前提' :
      level.theoremHeader.includes('('+rule.declaration+')') ? '前提' : '证明规则';
    const signature = rule.signature.slice(rule.name.length+3);
    const title=rule.label ? rule.label+' · ' : '';
    lines.push('| '+source+' | '+title+'`'+rule.name+'` | '+rule.description+' | `'+signature+'` |');
  }
  lines.push('');
}
await writeFile(new URL('../design/ring-reference.md',import.meta.url),lines.join('\n'));
