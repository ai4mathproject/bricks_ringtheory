import {witnessField,witnessBinder,witnessCaption} from '../../ui/witness-types.js';
import {groupEnd} from '../../ui/lean-words.js';
import {asArgument} from '../../ui/term-bricks.js';
import {msg} from '../../i18n/ui.js';
import {builtInStep} from '../../ui/model.js';

// The reference proof is deliberately not an input to this control.
export function witnessKind(target='',block) {
  const t=(target ?? '').replace(/\s+/gu,'');
  if (block?.integerPair && t.startsWith('∃') && Array.isArray(witnessField(target,block).type)) return 'integers';
  if (block?.numericAnswer && t.startsWith('∃') && witnessField(target,block).type==='Nat') return 'numeral';
  if (block && !block.pairInput && !block.coordinate) return t.startsWith('∃') ? 'term' : null;
  if (block?.coordinate && !t.startsWith('∀') && t.endsWith('∈ℤ[ⅈ]')) return 'real';
  if (block?.coordinate && /^∃r(?:_\d+)?s(?:_\d+)?,/u.test(t)) return 'real';
  if (block?.coordinate && /^∃s(?:_\d+)?,/u.test(t)) return 'imag';
  if (/^∃k(?::Nat)?,0<k∧k•/u.test(t)) return 'period';
  if (/^∃xy(?::R)?,/u.test(t)) return 'x';
  if (/^∃y(?::R)?,/u.test(t)) return 'y';
  return null;
}

export function witnessStep(block,kind,text) {
  let input=text.trim().replaceAll('，',',').replaceAll('（','(').replaceAll('）',')').replaceAll('−','-');
  if (kind==='integers' || (block.coordinate && (kind==='real' || kind==='imag'))) {
    // Accept textbook products such as ab and a·b as well as Lean syntax.
    input=input.replaceAll('×','*').replaceAll('·','*').replace(/\b([abcd])([abcd])\b/gu,'$1*$2');
    // For a negative product, keep the minus outside the entire product.
    // This is the normal form used by the additive inverse law.
    if (kind==='integers') input=input.replace(/(^|,)\s*-\s*([abcd])\s*\*\s*([abcd])(?=\s*(,|$))/gu,'$1-($2*$3)');
    if (input.includes(',') && input.startsWith('(') && groupEnd(input,0)===input.length) input=input.slice(1,-1);
    const parts=input.split(',').map(x=>x.trim());
    if (parts.length>(kind==='imag'?1:2) ||
        parts.some(x=>!x || x==='_' || !/^[\p{L}\p{N}_'₀-₉ +*()\-]+$/u.test(x))) return null;
    return builtInStep(block,parts.map(asArgument).join(', '),true);
  }
  if (kind==='term' && block.binaryTriple) {
    const match=/^([01])\s*,\s*([01])\s*,\s*([01])$/u.exec(input.replace(/^\((.*)\)$/u,'$1'));
    return match?builtInStep(block,'('+match.slice(1).join(',')+')',true):null;
  }
  if (kind==='term') {
    if (block.dyadic) {
      input=input.replaceAll('ℓ','l').replaceAll('·','*').replaceAll('×','*')
        .replaceAll('2ᵏ','2^k').replaceAll('2ˡ','2^l')
        .replace(/\b([ab])([ab])\b/gu,'$1*$2').replace(/\b([ab])(?=2\^)/gu,'$1*');
    }
    if (!input || input==='_' || /[;\r\n?]|--|\/-/u.test(input)) return null;
    return builtInStep(block,asArgument(input),true);
  }
  if (kind==='period'||kind==='numeral') {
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

// These goals use local notation or hide the types of their binders. Supply
// only the mathematical type. The shared UI is responsible for its wording.
export function productType({name}) {
  if(name==='k') return 'Nat';
  if(name==='x'||name==='y') return 'Prod';
}

export function coordinateType({target}) {
  const kind=witnessKind(target,{coordinate:true});
  return kind==='real'?['Int','Int']:'Int';
}

export function dyadicField(target,translate=msg) {
  const {name}=witnessBinder(target);
  if(!name || !/^[mnkl](?:_\d+)?$/u.test(name)) return null;
  const quotient=target.includes(' / ');
  const numerator=name[0]==='m' || (quotient && name[0]==='n');
  const part=quotient ? ('mk'.includes(name[0])?'x':'y') : '';
  const type=numerator?'Int':'Nat';
  return {numerator,part,type,caption:witnessCaption(type,name,translate)};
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
  const fallback=block.coordinate ? 'coordinate'
    : block.pairInput ? (/^\d+$/u.test(initial?.argument) ? 'period' : 'pair') : 'term';
  let kind, next, lastTarget;
  function paint() {
    next=witnessStep(block,kind,field.value);
    error.hidden=!field.value.trim() || !!next;
    error.textContent=error.hidden ? ''
      : block.binaryTriple ? msg('请填三个系数，用逗号分隔。每个系数是 0 或 1。','Enter three binary coefficients, separated by commas.')
      : kind==='term' ? msg('请填写一个元素或表达式。','Enter one element or expression.')
      : kind==='integers' ? msg('请填整数或整系数表达式，两个式子用逗号隔开。','Enter integer expressions, separated by a comma.')
      : kind==='real' ? msg('可填实部，或用逗号分隔实部和虚部。','Give the real part, or both parts separated by a comma.')
      : block.coordinate ? msg('请填写整数或整系数表达式。','Enter an integer or an integer expression.')
      : kind==='period'||kind==='numeral' ? msg('请输入自然数。','Enter a natural number.')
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
    const stage=witnessKind(target,block) ?? (initial ? fallback : null);
    if (!initial && (kind!==stage || target!==lastTarget)) field.value='';
    lastTarget=target;
    kind=stage;
    const input=witnessField(target,block);
    // A single-coordinate step remains editable as one integer on the canvas.
    const single=initial && (kind==='real'||kind==='integers') && !initial.argument.includes(',');
    caption.textContent=single ? witnessCaption('Int',input.name) : input.caption;
    field.placeholder=kind==='period'||kind==='numeral' ? msg('自然数','Natural number')
      : block.binaryTriple ? '(a,b,c)'
      : block.pairInput ? '(a,b)'
      : kind==='integers' ? msg('两个表达式，用逗号分隔','Two expressions, separated by a comma')
      : kind==='real' ? msg('实部, 虚部（可分两次填）','Real, imaginary (or one at a time)')
      : input.type==='Nat' ? msg('自然数或表达式','Natural number or term')
      : input.type==='Int' ? msg('整数或表达式','Integer or term')
      : msg('变量或表达式','Variable or expression');
    field.inputMode=kind==='period'||kind==='numeral'?'numeric':'text';
    paint();
    return !!kind;
  }};
}
