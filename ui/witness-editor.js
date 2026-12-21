import {groupEnd} from './lean-words.js';
import {msg} from '../i18n/ui.js';
import {builtInStep} from './model.js';

// The reference proof is deliberately not an input to this control.
export function witnessKind(target='') {
  const t=(target ?? '').replace(/\s+/gu,'');
  if (/^∀(?:\(j:Nat\)|j:Nat|j),0<j→j<\d+→j•\(0,2\)≠\(0,0\)$/u.test(t)) return 'earlier';
  if (/^∃k(?::Nat)?,0<k∧k•/u.test(t)) return 'period';
  if (/^\(funx=>∃ab,x=gab\)(?:0|1|\(x[-*]y\))$/u.test(t)) return 'real';
  if (/^∃a(?:_\d+)?b(?:_\d+)?,/u.test(t)) return 'real';
  if (/^∃b(?:_\d+)?,/u.test(t)) return 'imag';
  if (/^∃xy(?::R)?,/u.test(t)) return 'x';
  if (/^∃y(?::R)?,/u.test(t)) return 'y';
  return null;
}

export function witnessStep(block,kind,text) {
  let input=text.trim().replaceAll('，',',').replaceAll('（','(').replaceAll('）',')').replaceAll('−','-');
  if (block.coordinate && (kind==='real' || kind==='imag')) {
    // Accept textbook products such as ab and a·b as well as Lean syntax.
    input=input.replaceAll('×','*').replaceAll('·','*').replace(/\b([abcd])([abcd])\b/gu,'$1*$2');
    if (!input || !/^[\p{L}\p{N}_'₀-₉ +*()\-]+$/u.test(input)) return null;
    const atomic=/^[\p{L}\p{N}_'₀-₉]+$/u.test(input);
    const wrapped=input.startsWith('(') && groupEnd(input,0)===input.length;
    return builtInStep(block,atomic||wrapped?input:'('+input+')',true);
  }
  if (kind==='earlier') {
    if (/^\[.*\]$/u.test(input)) input=input.slice(1,-1).trim();
    if (!/^[0-5](?:\s*,\s*[0-5])*$/u.test(input)) return null;
    return builtInStep(block,'['+input.replace(/\s+/gu,'')+']',true);
  }
  if (kind==='period') {
    if (!/^\d+$/u.test(input)) return null;
    return builtInStep(block,String(BigInt(input)),true);
  }
  if (kind!=='x' && kind!=='y') return null;
  if (input.startsWith('(') && input.endsWith(')')) input=input.slice(1,-1).trim();
  const pair=/^(-?\d+)\s*,\s*(-?\d+)$/u.exec(input);
  if (!pair) return null;
  const a=BigInt(pair[1]), b=BigInt(pair[2]);
  return builtInStep(block,'('+a+','+((b%6n+6n)%6n)+')',true);
}

export function createWitnessEditor(doc,{block,initial,onPreview,onCommit}) {
  const node=doc.createElement('div');
  node.className='witness-fields';
  const label=doc.createElement('label');
  const caption=doc.createElement('span');
  const field=doc.createElement('input');
  field.type='text';
  field.autocomplete='off';
  field.spellcheck=false;
  field.value=initial?.argument ?? '';
  label.append(caption,field);
  const error=doc.createElement('small');
  error.setAttribute('role','status');
  node.append(label,error);
  const save=doc.createElement('button');
  save.type='button';
  save.textContent=msg('应用修改','Apply changes');
  if (initial) node.append(save);
  let kind, next;
  function paint() {
    next=witnessStep(block,kind,field.value);
    error.hidden=!field.value.trim() || !!next;
    error.textContent=error.hidden ? '' : block.coordinate ? msg('请填写整数或整系数表达式。','Enter an integer or an integer expression.') : kind==='earlier' ? msg('请用逗号分隔 0 到 5 的余数。','Separate residues from 0 to 5 by commas.') : kind==='period'
      ? msg('请输入自然数。','Enter a natural number.')
      : msg('请填两个整数，中间用逗号隔开。','Enter two integers separated by a comma.');
    save.disabled=!next || next.text===initial?.text;
    onPreview?.(next);
  }
  function commit() { if (!save.disabled) onCommit?.(next); }
  save.addEventListener('click',commit);
  field.addEventListener('input',paint);
  field.addEventListener('keydown',event=>{
    if (initial && event.key==='Enter' && !event.isComposing) {event.preventDefault();commit();}
  });
  return {node,update(target) {
    const detected=witnessKind(target);
    const list=block.code.startsWith('apply checkEarlier ');
    const stage=block.coordinate ? (['real','imag'].includes(detected)?detected:initial?'coordinate':null) : initial ? (list ? 'earlier' : /^(?:period|x|y)$/u.test(detected) ? detected : /^\d+$/u.test(initial.argument) ? 'period' : 'pair')
      : (detected==='earlier')===list ? detected : null;
    if (!initial && kind!==stage) field.value='';
    kind=stage;
    caption.textContent=kind==='real'?msg('实部','Real part'):kind==='imag'?msg('虚部','Imaginary part'):
      kind==='coordinate'?msg('坐标','Coordinate'):kind==='earlier'?msg('余数','Residues'):kind==='period'?msg('周期 k','Period k'):
      kind==='pair'?msg('元素','Element'):msg('元素 ','Element ')+(kind||'');
    field.placeholder=block.coordinate?msg('整数或表达式','Integer or term'):kind==='earlier'?msg('用逗号分隔','Comma-separated'):kind==='period'?msg('正整数','Positive integer'):'(a,b)';
    field.inputMode=kind==='period'?'numeric':'text';
    paint();
    return !!kind;
  }};
}
