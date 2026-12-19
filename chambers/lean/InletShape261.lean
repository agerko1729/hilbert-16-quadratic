import InletChart261

/-! Simple poles and their possible orders at a positive marked zero. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def Split:=a.v<0 ∧ 0<a.w ∧ a.w<1
def Outer:=0<a.u ∧ a.w<1
def Inner:=0<a.u ∧ a.u<1 ∧ 1<a.v
theorem det_at (hx:x∈a.poles) (hn:x≠0) (t:ℝ):det (a.F t) (point x)*x=a.q*a.slope x:=by
  apply mul_right_cancel₀ hn
  have hh:=a.det_point t hn
  rw [(a.prod_eq _).mpr hx] at hh
  linarith only [hh]
namespace Valid
variable {a} (h:a.Valid)
include h
theorem one:a.u≠1 ∧ a.v≠1 ∧ a.w≠1:=by
  have hd:=h.pos.ne'
  simp only [Δ,mul_ne_zero_iff,sub_ne_zero] at hd
  exact ⟨hd.1.1.2.symm,hd.1.2.symm,hd.2.symm⟩
theorem unz:a.u≠0 ∧ a.v≠0 ∧ a.w≠0:=by
  have hd:=h.2.2.2.1.ne'
  simp only [C,mul_ne_zero_iff] at hd
  exact ⟨hd.1.1.2,hd.1.2,hd.2⟩
theorem sorted:a.u<a.v ∧ a.v<a.w ∧ a.u<a.w:=⟨h.2.1,h.2.2.1,h.2.1.trans h.2.2.1⟩
theorem slopes (hx:x∈a.poles):a.slope x≠0:=by
  obtain ⟨hu,hv,hw⟩:=h.one
  obtain ⟨ha,hb,hc⟩:=h.sorted
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
    simp [slope,sub_eq_zero,hu,hv,hw,hu.symm,hv.symm,hw.symm,ha.ne,hb.ne,hc.ne,ha.ne',hb.ne',hc.ne']
theorem simple (t:ℝ):SimpleZeros (a.F t):=by
  intro p he
  have hx:=h.root he
  obtain ⟨hn,hr⟩:=a.read he
  have hh:=a.det_at hx hn t
  rw [hr] at hh
  exact left_ne_zero_of_mul (hh.trans_ne (mul_ne_zero h.1.1.ne' (h.slopes hx)))
theorem order:a.Split ∨ a.Outer ∨ a.Inner:=by
  have hv:=h.sorted
  have hp:0<a.u*a.v*a.w:=pos_of_mul_pos_right (by simpa [C,mul_assoc] using h.2.2.2.1) h.1.1.le
  have hd:0<(1-a.u)*(1-a.v)*(1-a.w):=pos_of_mul_pos_right (by simpa [Δ,mul_assoc] using h.pos) h.1.1.le
  rcases mul_pos_iff.mp hp with ⟨hu,hw⟩|⟨hu,hw⟩
  swap
  · exact (hu.not_ge (mul_pos_of_neg_of_neg (hv.2.2.trans hw) (hv.2.1.trans hw)).le).elim
  rcases mul_pos_iff.mp hd with ⟨ha,hb⟩|⟨ha,hb⟩
  · rcases mul_pos_iff.mp hu with ⟨hu,_⟩|⟨_,hu⟩
    · exact .inr (.inl ⟨hu,sub_pos.mp hb⟩)
    exact .inl ⟨hu,hw,sub_pos.mp hb⟩
  rcases mul_neg_iff.mp ha with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inr (.inr ⟨pos_of_mul_pos_left hu (one_pos.trans (sub_neg.mp hb)).le,sub_pos.mp ha,sub_neg.mp hb⟩)
  exact (hv.1.not_gt ((sub_pos.mp hb).trans (sub_neg.mp ha))).elim
end Valid
end Sheet

end Chambers.Sct.Inlet
