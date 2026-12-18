import AscendFenceRegion261

/-! A mixed saddle separatrix at an equal damping-root
ordinate defines a strict comparison graph for the entire
upper cone in the two forcing coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p r : Params} (u : Flight r)

theorem Flight.ratio_bound : ∃ C, 0<C ∧ ∀ y, 0<y → |u.ratioTerm y|≤C :=
  Flight.bounded_positive (fun _ h => u.ratioTerm_cont h) u.ratioTerm_low u.ratioTerm_high

theorem Flight.guard (hp : Ascend.LargerSide p) (hq : p.q=r.q) (hC : p.C=r.C)
    (hm : ∀ y, 0<y → u.ratioTerm y*Flight.run p (u.tangent y) y<res p (u.tangent y) y) :
    Nonempty (Fence p) :=
  ⟨⟨hp,r,hq,hC,u,u.tangent,u.ratioTerm,fun {_} h => u.tangent_rate h,
    u.tangent_bound,u.ratio_bound,u.end_high,u.ratioTerm_high,hm⟩⟩

theorem excess_diff (hq : p.q=r.q) (hC : p.C=r.C) (s v y : ℝ) :
    res p s y-v*Flight.run p s y-(res r s y-v*Flight.run r s y)=
      (p.e-r.e+(r.A-p.A)*s+((2*r.q-1)*s+1-v)*(off p-off r))*y+
      (p.j-r.j+((1-p.A)*off p-(1-r.A)*off r)+r.q*(off p^2-off r^2)
        -(s+v)*(g p-g r)-(2*r.q*s+1-v)*(dip p-dip r)) := by
  unfold res Flight.run Params.k
  rw [hq,hC]
  ring

structure Beyond (p r : Params) : Prop where
  q : p.q=r.q
  C : p.C=r.C
  A : p.A=r.A
  e : r.e≤p.e
  j : r.j≤p.j
  either : r.e<p.e ∨ r.j<p.j

include u in
theorem Flight.dominates (hp : Ascend.LargerSide p) (w : Beyond p r) : Nonempty (Fence p) := by
  apply u.guard hp w.q w.C
  intro y hy
  have hd := excess_diff w.q w.C (u.tangent y) (u.ratioTerm y) y
  have he : u.ratioTerm y*Flight.run r (u.tangent y) y=res r (u.tangent y) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  have hg : g p=g r := by simp only [g,w.q,w.A]
  have ho : off p=off r := by simp only [off,w.q,w.A]
  have hl : dip p=dip r := by simp only [dip,hg,w.q]
  rw [he,hg,ho,hl,w.A] at hd
  simp only [sub_self,zero_mul,mul_zero,add_zero,sub_zero] at hd
  rcases w.either with h|h
  · linarith only [hd,mul_pos (sub_pos.mpr h) hy,w.j]
  linarith only [hd,mul_nonneg (sub_nonneg.mpr w.e) hy.le,h]

theorem Beyond.mirror (hA : p.A=r.A) (hp : 0<p.A) (hq : p.q=r.q) (hC : p.C=r.C)
    (he : p.e≤r.e) (hj : r.j≤p.j) (hv : p.e<r.e ∨ r.j<p.j) : Beyond p.flipped r.flipped := by
  refine ⟨hq,hC,by simp [Params.flipped,hA],?_,?_,?_⟩
  · change -r.e/r.A≤ -p.e/p.A
    rw [←hA]
    exact div_le_div_of_nonneg_right (neg_le_neg he) hp.le
  · change r.j/r.A^2≤p.j/p.A^2
    rw [←hA]
    exact div_le_div_of_nonneg_right hj (sq_nonneg _)
  rcases hv with h|h
  · left
    change -r.e/r.A< -p.e/p.A
    rw [←hA]
    exact div_lt_div_of_pos_right (neg_lt_neg h) hp
  right
  change r.j/r.A^2<p.j/p.A^2
  rw [←hA]
  exact div_lt_div_of_pos_right h (sq_pos_of_pos hp)

end Chambers.Bautin.Sky
