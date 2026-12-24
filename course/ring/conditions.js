// Match a hypothesis by type, independently of its local name.
export const conditions = {
  "1-1": {
    "0 < n": "n 是正整数",
    "0 < 0": "零小于零，不可能成立",
    "0 = 0": "等式两边已相同",
    "n < n": "一个数不可能小于自身",
    "∀ (x : R), 0 • x = (0,0)": "任意元素的零倍都是零",
    "n • (1, 0) = (0, 0)": "将 (1,0) 代入全称假设得到的等式",
    "n = 0": "比较第一项，得到 n 等于零",
    "∀ (x : R), n • x = (0,0)": "每个元素加 n 次都得到零",
    "∀ x : R, n • x = (0,0)": "每个元素加 n 次都得到零",
    "∀ x, n • x = (0,0)": "每个元素加 n 次都得到零"
  },
};

// Context declarations whose meaning depends on their role in one exercise.
// Lean may group adjacent names of the same type on one line.
export const declarations = {
  '1-3': {N:'高斯范数',unit:'判断元素能否求逆',z:'待证不可约的高斯整数'},
  '1-4': {D:'把 m、k 组成分数 m/2ᵏ'},
};

export const bindingTypes = {
  R:'环中的元素', G:'高斯整数', C:'复数', Q:'有理数', P:'多项式', F:'域中的元素',
  E:'扩环中的元素', M:'模中的元素', Elem:'扩域中的元素', Field:'域',
  Nat:'自然数', Int:'整数', Bool:'二元域中的系数', Prop:'命题', Type:'类型',
  'R→Prop':'用成员条件表示的子集','(C→Prop)→Prop':'判断是否构成子环',
  '(Q→Prop)→Prop':'判断是否构成子环','P→Nat':'多项式的次数',
  'Int→P':'整数对应的常数多项式','F→P':'域元素对应的常数多项式',
  'Q→P':'有理数对应的常数多项式','Nat→Prop':'判断自然数是否为素数',
};
