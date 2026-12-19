import SkiesCoastLinked261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {t:ℝ}
def bar (w:Data):=(w.k-1)*a w*b w-w.C*(a w+b w)
theorem bar_eq (w:Data):(hi w).δ=bar w+rate w:=by
  unfold Mast.δ hi bar rate a b Data.U₁ Data.m Data.N;ring
theorem flat_bar (h:w.Roots) (hw:Weak w):(hi w).δ=bar w:=by
  rw [bar_eq,show rate w=0 from h.tq.symm.trans (by rw [hw,mul_zero]),add_zero]
theorem bar_J (h:w.Roots):bar w= -(w.C*a w*b w)*(J w+1/a w+1/u w):=by
  unfold J bar;field_simp [h.hC.ne',(posA h).ne',(posB h).ne',(posU h).ne'];ring
theorem bar_falls (h:w.Roots) (ht:0≤t):bar (shore w t)≤bar w:=by
  have he:bar (shore w t)=bar w-(w.k-1)*t*(w.A-w.B+t):=by
    unfold bar a b shore atRate Data.skew exchange;ring
  rw [he];exact sub_le_self _ (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.k.le) ht) (add_nonneg (sub_nonneg.mpr h.hA.le) ht))
structure Head (w:Data):Prop where
  roots:w.Roots
  weak:Weak w
  south:test w≤0
  line:bar w≤0
namespace Head
variable (h:Head w)
include h
theorem ell:Median.ell w<0:=by
  rcases le_or_gt 0 (H w) with ha|ha
  · exact Land.ell ⟨h.roots,h.weak,h.south,ha⟩
  rw [coeff h.roots];apply mul_neg_of_pos_of_neg (mul_pos h.roots.hC (span_pos h.roots))
  have he:=h.line
  rw [bar_J h.roots,neg_mul,neg_nonpos] at he
  have hv:=nonneg_of_mul_nonneg_right he (mul_pos (mul_pos h.roots.hC (posA h.roots)) (posB h.roots))
  have hk:=mul_lt_mul_of_pos_right (H_ge h.roots) (one_div_pos.mpr (posU h.roots))
  rw [neg_mul,mul_one_div_cancel (posU h.roots).ne'] at hk
  unfold L;linarith only [hk,mul_nonpos_of_nonpos_of_nonneg ha.le hv]
theorem clean:Hopf.Clean w.f w.q:=by
  have hl:=low_delta h.roots h.south h.weak
  have hr: (hi w).δ≤0:=(flat_bar h.roots h.weak).trans_le h.line
  apply void_clean h.roots h.weak
  · apply void_of h.roots h.weak (strict_both h.roots h.weak.le hl.le hr)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rintro ⟨G,hG⟩
    rcases strong (at_roots h.roots t) (at_neg h.roots ht) hG with he|he
    · exact h.south.not_gt he.1
    have hb:0<(hi (atRate w t)).δ:=he.2.2.2
    rw [bar_eq,rt] at hb
    exact (add_neg_of_nonpos_of_neg h.line ht).not_ge hb.le
  intro hc
  obtain ⟨N⟩:=network_of_circuit hc
  rcases circuit_type h.roots (pivot h.roots (weak_turn h.roots h.weak) N) with hh|hh|hh
  · exact hl.not_gt hh.2.1
  · exact hr.not_gt hh.2.2
  exact hl.ne hh.1
theorem lift:Lifted 1 w:=lift_clean h.roots one_ne_zero h.ell.ne h.clean
theorem linked:Jet.Linked w:=by
  apply stroll h.roots h.weak h.south
  intro t ht hu
  have hp:=shore_roots h.roots ht
  exact (show Head (shore w t) from ⟨at_roots hp 0,at_weak hp,hu,(bar_falls h.roots ht.1).trans h.line⟩).lift
end Head
end Chambers.Skies.Median.Coast