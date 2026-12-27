from pathlib import Path
src=Path('Rank.lean').read_text() + Path('Bound.lean').read_text()
src=src[src.index('def OK '):]
src=src.replace('| lam t => OK k q q t','| lam t => OK k p q t').replace('OK k q q f ∧','OK k p q f ∧')
src=src.replace('exact ih ok _ _ b b','exact ih ok _ _ a b').replace('l ok.1 _ _ b b','l ok.1 _ _ a b').replace('apply ih ok _ _ b b (belowRefl _)','apply ih ok _ _ a b rs').replace('l ok.1 _ _ a b (belowRefl _)','l ok.1 _ _ a b rs')
src=src.replace('(l : OK k q q m)','(l : OK k p q m)').replace('body l (give a) id d','body l (give a) id (belowRefl _)')
src=src.replace('exact ih (belowRefl _) ok','exact ih d ok').replace('l (belowRefl _) ok.1','l d ok.1')
src=src.replace('| .lam t => ht t + 1','| .lam t => ht t').replace('max (ht f) (ht x) + 1','max (ht f) (ht x + 1)')
src=src.replace('    simp only [drop,ht] at lim\n    exact ih (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i))','    exact ih lim a b')
src=src.replace('⟨l (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i)),','⟨l (d:=d) (by omega) a b,')
src=src.replace('have pos : 1 ≤ ht (drop t) := by cases drop t <;> simp [ht]', 'have pos : 1 ≤ ht (drop t) := by\n      suffices tpos : ∀ {A : Type}, ∀ u : T A, 1 ≤ ht u from tpos _\n      intro A u;induction u <;> simp [ht] <;> omega')
for s in ('ht','OK','safeRn','safePs','rid','weaken','keeps','bounded','initial','geometry','cone','bestBound','zero','Covers'):
    import re
    src=re.sub(r'\b'+s+r'\b',s+'R',src)
src=src[:src.index("def Below")] + src[src.index("theorem safeRnR"):]
Path('Right.lean').write_text(src)
