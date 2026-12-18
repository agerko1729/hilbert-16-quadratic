import SingleSector261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
variable {v k A m r u : ℝ}

theorem Sector.node (w : Sector A m r u) (hc : A-1≤2*m*r) :
    4*det (wall v k A m r u) (-1,0)≤tr (wall v k A m r u) (-1,0)^2 := by
  have hA := (zero_lt_one.trans w.width).ne'
  have hu : 4*(A-1)≤(2*m+r)^2 := by nlinarith only [hc,sq_nonneg (2*m-r)]
  have he : det (wall v k A m r u) (-1,0)=(2*v*k)^2*(A-1) := by
    rw [wall,F,Pair.index];unfold P;dsimp;field_simp;ring
  rw [he,wall,trace₂]
  nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (2*v*k))]

theorem Sector.aligned (w : Sector A m r u) (hv : 0<v) (hk : 0<k) (hm : A-1<2*m*r) :
    (model v k A m r u).Pure := by
  obtain ⟨ha,hb,hc⟩ := w.half hv hk
  have hs := w.full hv hk
  apply Pair.RailData.aligned hs ha hb hc
  · rw [wall_eq]; exact w.node hm.le
  rw [wall_eq]
  intro p hp he
  obtain ⟨hh,hx⟩ := w.line hv hk p hp he
  have hA := (zero_lt_one.trans w.width).ne'
  have hq : AlignMark.turn (wall v k A m r u) (-1,0) p =
      2*v*k^2*p.2^2*(2*m*r-(A-1)) := by
    simp [AlignMark.turn,wall,F,Pair.form,P,jac,act,wedge,hh]
    field_simp;ring
  rw [hq]
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hv) (sq_pos_of_pos hk)) (sq_pos_of_ne_zero hx))
    (sub_pos.mpr hm)

theorem automatic (hA : 1<A) (hu : A<u) (hm : m^2<u)
    (hm' : m<0) (hr' : r<0) (hg : A-1≤2*m*r) : Sector A m r u := by
  have he : 0<u := (zero_lt_one.trans hA).trans hu
  have hd : 2*m+r<0 := by linarith only [hm',hr']
  refine ⟨hA,hu,hm,hd,hr'.ne,?_⟩
  have hv : u-1≤u-A+2*m*r := by linarith only [hg]
  have ht : sign A m r u ≤ u*(2*m+r*(2*u-1-A)) := by
    have h₁ := mul_le_mul_of_nonpos_left hv hd.le
    have h₂ := mul_le_mul_of_nonpos_left hv (mul_neg_of_neg_of_pos hr' he).le
    unfold sign L
    linarith only [h₁,h₂]
  have hs : 0<2*u-1-A := by linarith only [hu,hA]
  exact ht.trans_lt (mul_neg_of_pos_of_neg he (add_neg (mul_neg_of_pos_of_neg (by norm_num) hm')
    (mul_neg_of_neg_of_pos hr' hs)))

theorem Sector.negative (w : Sector A m r u) (hg : A-1≤2*m*r) : m<0 ∧ r<0 := by
  have hv : 0<m*r := by linarith only [w.width,hg]
  rcases mul_pos_iff.mp hv with he|he
  · linarith only [he.1,he.2,w.other]
  exact he

theorem aligned_mem (w : Sector A m r u) (hv : 0<v) (hk : 0<k) (hg : A-1<2*m*r) :
    pair v k A m r u ∈ Pair.mixed := by
  have hu := (w.aligned hv hk hg).inside
  rw [Pair.ride,wall_eq] at hu
  exact hu
end Chambers.Twin.Branch.Mixed