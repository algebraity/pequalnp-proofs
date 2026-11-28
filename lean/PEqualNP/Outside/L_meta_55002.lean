import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55002

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [10, 15]⟩], 16⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_rows : ∀ i j : Fin 6, witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115507 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_55002

theorem PEqualNP.Outside.L_meta_55002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115507 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_55002.witness, PEqualNP.Outside.L_meta_55002.witness_fanInTwo, by decide, PEqualNP.Outside.L_meta_55002.witness_rows⟩
