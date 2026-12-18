import SkiesMiddleInland261
import DulacBoundary261

/-! A circuit reaching the equator has the opposite
test signs to a circuit using the finite saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
theorem ends {f : Coeff} {N : Network f} (hn : ¬N.Interior) :
    (∃x:Plane,(x,0)∈N.knots ∧ 0<radial f (x,0)) ∧ (∃x:Plane,(x,0)∈N.knots ∧ radial f (x,0)<0) := by
  have hh : ∃a b z,N.Track a b z ∧ ∀t,(z t).2=0 := by
    by_contra he
    rcases N.height.sided (fun i j z e hz=>he ⟨_,_,_,e,hz⟩) with h|h
    · exact hn h
    obtain ⟨a,ha⟩ := N.inhabit
    exact (h a (N.knot_mem ha)).not_ge (N.isSaddle ha).1.2
  obtain ⟨⟨p,u⟩,⟨q,v⟩,z,e,hz⟩ := hh
  have hu : u=0 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp e.start)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun t => (hz t).symm)))
  have hv : v=0 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp e.stop)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun t => (hz t).symm)))
  subst u;subst v
  obtain ⟨hp,hq⟩ := Dulac.boundary_turn e hz
  exact ⟨⟨_,e.left,pos_of_mul_pos_right (Equator.data (N.isSaddle e.left)).2.2.2 hp.le⟩,
    ⟨_,e.right,neg_of_mul_pos_right (Equator.data (N.isSaddle e.right)).2.2.2 hq.le⟩⟩

namespace Mast
variable {w : Data} (r : Mast w) (h : w.Roots) {N : Network w.f} (hn : N.Pivot w.q) {q : Plane}
include h hn
theorem height_rad (he : (q,0)∈N.knots) : radial w.f (q,0)=q.1 := by
  have hy := h.rotQ (.inr ⟨_,hn,rfl⟩) (N.knot_mem he)
  have ht := congrArg (fun p:Space=>p.1.2) (N.isSaddle he).2.1
  rw [compact,h.high_move] at ht
  simp [Data.arcQ] at ht
  apply mul_right_cancel₀ hy.ne'
  linarith only [ht]

theorem far (hb : ¬N.Interior) : ∃x:Plane,(x,0)∈N.knots ∧ r.σ*x.1<0 := by
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := ends hb
  rw [height_rad h hn hx] at hx'
  rw [height_rad h hn hy] at hy'
  rcases r.one with he|he
  · exact ⟨_,hy,by rw [he,one_mul];exact hy'⟩
  exact ⟨_,hx,by rw [he,neg_one_mul,neg_lt_zero];exact hx'⟩

theorem relation (he : (q,0)∈N.knots) (ht : r.σ*q.1<0) :
    ∃x,r.σ*x<0 ∧ x*r.arc (q,0)+r.δ*q.1*q.2=0 := by
  have hp : 0<q.2 := h.rotQ (.inr ⟨_,hn,rfl⟩) (N.knot_mem he)
  have hb : 0<r.σ*r.b := by
    rcases r.shape with ⟨_,hb,ho⟩|⟨_,hb,ho⟩
    · rw [hb,ho,one_mul];exact h.posA
    rw [hb,ho,neg_one_mul,neg_neg];exact h.v
  refine ⟨(w.k-1)*q.1-w.k*w.C*r.b*q.2,?_,?_⟩
  · linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr h.k) ht,mul_pos (mul_pos (mul_pos h.posK h.hC) hb) hp]
  have hg := (Equator.data (N.isSaddle he)).2.2.1
  change wedge q (hom w.f q 0)=0 at hg
  rw [r.velo h (q,0)] at hg
  unfold arc alt edge Data.arcQ wedge at *
  apply mul_left_cancel₀ hp.ne'
  dsimp at hg ⊢
  linear_combination -hg

theorem coast (hb : ¬N.Interior) : r.σ*r.δ≤0 := by
  by_contra! hd
  obtain ⟨q,hq,ht⟩ := r.far h hn hb
  obtain ⟨x,hx,he⟩ := r.relation h hn hq ht
  have hp : 0<q.2 := h.rotQ (.inr ⟨_,hn,rfl⟩) (N.knot_mem hq)
  have hc := r.confines h hn (right_ne_zero_of_mul hd.ne') (N.knot_mem hq)
  linarith only [mul_nonpos_of_nonpos_of_nonneg hx.le hc,
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd ht) hp,congrArg (r.σ^2*·) he]
end Mast
end Chambers.Skies.Median