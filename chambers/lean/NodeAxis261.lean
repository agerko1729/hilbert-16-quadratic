import NodeTilt261

/-!
# One affine saddle and three directions at infinity

Moving the vertical saddle direction either way joins the two
horizontal patches. No transversality of the initial frame is needed.
-/
open Set
noncomputable section
namespace Chambers.Node.Pair
open Chambers.Affine

theorem horizontalize {A r : Matrix2} {p : Plane} (hn : Nodal A) (hr : Shape r)
    (hf : make A r ∈ Locus 0 3) (hp : Rising (make A r) p) (hx : 0 < p.1) :
    ∃ B s, Nodal B ∧ Shape s ∧ Rising (make B s) (1,0) ∧
      (∀ a : ℝ, hom (make A r) p 0 = a • p → make B s 3 = a) ∧
      JoinedIn (Locus 0 3) (make A r) (make B s) := by
  let M : Matrix2 := (p,axis)
  have hm : 0 < determinant M := by simpa [determinant,wedge,axis,M] using hx
  have he : act (inv M) p = (1,0) := by
    have ht : act M (1,0) = p := by simp [act,M]
    rw [←ht,inv_act _ _ hm.ne']
  obtain ⟨B,s,hb,hs,h,j⟩ := join_frames hf (hr.node hn) hm (zero_axis _ _)
  have hu := hp.push h
  rw [he] at hu
  refine ⟨B,s,hb,hs,hu,?_,j⟩
  intro a ha
  have h₀ := h.boundary p
  rw [he,ha,act_scale,he] at h₀
  simpa [hom] using congrArg Prod.fst h₀

theorem delta_pos {f : Coeff} (hf : f ∈ Locus 0 3) : 0 < delta f := by
  by_contra h
  have h₁ : angularTag f = 1 := ite_eq_right h
  have h₃ := hf.2.2.1
  omega

theorem meets_both {A r : Matrix2} (hn : Nodal A) (hr : Shape r)
    (hf : make A r ∈ Locus 0 3) (hp : Rising (make A r) axis) {k : ℝ} (hk : k ≠ 0) :
    ∃ B s, Nodal B ∧ Shape s ∧ Rising (make B s) (1,0) ∧ 0 < k*make B s 3 ∧
      JoinedIn (Locus 0 3) (make A r) (make B s) := by
  obtain ⟨ε,hε,hsm⟩ := Tilt.small hn hr hp (delta_pos hf)
  rcases lt_or_gt_of_ne hk with hk'|hk'
  · let t := ε/2
    have ht : 0 < t := half_pos hε
    have he : |t| < ε := by rw [abs_of_pos ht]; exact half_lt_self hε
    obtain ⟨hq,hl,hb,hs,hj⟩ := hsm t he
    obtain ⟨B,s,hB,hs',hv,ha,hi⟩ := horizontalize hb hr hj.target_mem hs ht
    refine ⟨B,s,hB,hs',hv,?_,hj.trans hi⟩
    rw [ha _ (Tilt.root _ _ _ hq)]
    exact mul_pos_of_neg_of_neg hk' hl
  · let t := -(ε/2)
    have ht : t < 0 := neg_neg_of_pos (half_pos hε)
    have he : |t| < ε := by simpa [t,abs_of_pos (half_pos hε)] using half_lt_self hε
    obtain ⟨hq,hl,hb,hs,hj⟩ := hsm t he
    have hp' := hs.scale (s:= -1) (by norm_num)
    have hl' : hom (Tilt.path A r t) ((-1:ℝ) • (t,1)) 0 =
        (-Tilt.L A r t) • ((-1:ℝ) • (t,1)) := by
      rw [show hom (Tilt.path A r t) ((-1:ℝ) • (t,1)) 0 = hom (Tilt.path A r t) (t,1) 0 by
        ext <;> simp [hom],Tilt.root _ _ _ hq]
      simp
    obtain ⟨B,s,hB,hs',hv,ha,hi⟩ := horizontalize hb hr hj.target_mem hp' (by simpa using ht)
    refine ⟨B,s,hB,hs',hv,?_,hj.trans hi⟩
    rw [ha _ hl']
    exact mul_pos hk' (neg_pos.mpr hl)

theorem meets_patch {A r : Matrix2} (hn : Nodal A) (hr : Shape r)
    (hf : make A r ∈ Locus 0 3) :
    ∃ B s, Nodal B ∧ Shape s ∧ Rising (make B s) (1,0) ∧
      JoinedIn (Locus 0 3) (make A r) (make B s) := by
  obtain ⟨p,hp⟩ := rising_exists hf
  rcases lt_trichotomy p.1 0 with h|h|h
  · obtain ⟨B,s,hb,hs,ht,_,hj⟩ :=
      horizontalize hn hr hf (hp.scale (s:= -1) (by norm_num)) (by simpa using h)
    exact ⟨B,s,hb,hs,ht,hj⟩
  · have hy : p.2 ≠ 0 := fun he => hp.1 (Prod.ext h he)
    have hp' := hp.scale (inv_ne_zero hy)
    have he : p.2⁻¹ • p = axis := by ext <;> simp [axis,h,hy]
    rw [he] at hp'
    obtain ⟨B,s,hb,hs,ht,_,hj⟩ := meets_both hn hr hf hp' (k:=1) one_ne_zero
    exact ⟨B,s,hb,hs,ht,hj⟩
  · obtain ⟨B,s,hb,hs,ht,_,hj⟩ := horizontalize hn hr hf hp h
    exact ⟨B,s,hb,hs,ht,hj⟩

def pivotA : Matrix2 := ((3,0),(0,1))
def pivotR : Matrix2 := ((0,-1),(-1/2,0))
def pivot := make pivotA pivotR

theorem pivot_nodal : Nodal pivotA := by norm_num [Nodal,pivotA,determinant,wedge,trace]
theorem pivot_shape : Shape pivotR := Test.shape (by norm_num [Test,pivotR])
theorem pivot_rising : Rising pivot axis := vertical_rising.mpr (by norm_num [pivotA,pivotR])
theorem pivot_mem : pivot ∈ Locus 0 3 := by
  apply pivot_shape.three pivot_nodal
  norm_num [delta,Binary.delta,lead3,lead4,lead5,lead9,lead10,lead11,pivotA,pivotR]

theorem joined_three {f : Coeff} (hf : f ∈ Locus 0 3) : JoinedIn (Locus 0 3) f pivot := by
  obtain ⟨A,r,hn,hr,hj⟩ := normalize hf
  obtain ⟨B,s,hb,hs,hv,hi⟩ := meets_patch hn hr hj.target_mem
  have hk : make B s 3 ≠ 0 := right_ne_zero_of_mul (horizontal_rising.mp hv).2.ne'
  obtain ⟨C,t,hc,ht,hw,hp,hm⟩ := meets_both pivot_nodal pivot_shape pivot_mem pivot_rising hk
  exact ((hj.trans hi).trans (Patch.same_sign hb hs hv hc ht hw hp)).trans hm.symm

end Chambers.Node.Pair

namespace Chambers.Node

theorem three_directions : IsPathConnected (Locus 0 3) :=
  ⟨Pair.pivot,Pair.pivot_mem,fun _ hf => (Pair.joined_three hf).symm⟩

end Chambers.Node
