import PivotRound261
import TurnRegular261

/-! A finite angularly oriented chain in arbitrary affine coordinates
can be used as a radial guard after translation and change of basis. -/
open Filter Set
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p u : Plane} {K : Set Plane} {M : Matrix2}

theorem sense_neg (f : Coeff) (p : Plane) : Network.sense (-f) p = -Network.sense f p := by
  simp [Network.sense,jac]; ring

theorem flip_time {z : ℝ → Space} (h : Trajectory f z) : Trajectory (-f) (fun t => z (-t)) := by
  simpa only [neg_one_smul,Function.comp_def] using
    h.clock (show (-1:ℝ) ≠ 0 by norm_num) (fun t => hasDerivAt_neg t)

theorem localArc.neg (h : localArc f K p) : localArc (-f) K p := by
  obtain ⟨z,hz,hw,he,ht⟩ := h
  exact ⟨_,flip_time hz,by simpa using hw,by simpa using he,fun t => ht (-t)⟩

theorem Round.neg (h : Round f p K) : Round (-f) p K := by
  refine ⟨by simp [Node.neg_vel,h.zero],by simpa [Node.neg_tr,Node.neg_det] using h.focus,
    h.size,h.outside,?_,?_,?_,?_⟩
  · intro q hq hv
    exact (h.through _ hq (by simpa [Node.neg_vel] using hv)).neg
  · intro q hq hv
    rw [Node.neg_det]
    exact h.saddle _ hq (by simpa [Node.neg_vel] using hv)
  · intro q hq hv
    have hh := h.turns _ hq (by simpa [Node.neg_vel] using hv)
    rw [sense_neg,Node.neg_vel]
    simp only [wedge,Prod.fst_neg,Prod.snd_neg] at *
    linarith only [hh]
  intro F ht
  apply h.closed (fun q => -F q)
  refine ⟨fun q hq => (ht.1 _ hq).neg,?_⟩
  intro z hz hw hK a b hab
  have he := ht.2 _ (flip_time hz) (fun t => hw (-t)) (fun t => hK (-t)) (neg_lt_neg hab)
  simpa using he

def planeMap (M : Matrix2) (u : Plane) (q : Plane) := act M q+u

theorem localArc.push (h : localArc f K p) (he : Pushes M u f g) :
    localArc g (planeMap M u '' K) (planeMap M u p) := by
  obtain ⟨z,hz,hw,hp,hK⟩ := h
  let F := he.orbital
  let s := F.speed hz
  let A := extFrame M u
  let w := (Projective.project A ∘ z) ∘ s.iso.symm
  have hm : Trajectory g w := F.motion hz s
  have h₀ : w 0 = Projective.project A (z 0) := by simp [w,s.zero_inv]
  have hr := Projective.rate_pos (ext_left M u he.nonsingular).injective
    (Projective.disk_ne (hz.mem 0))
  refine ⟨w,hm,?_,?_,?_⟩
  · rw [h₀]
    exact mul_pos (inv_pos.mpr hr) hw
  · rw [h₀,project_affine he.nonsingular _ hw.ne',hp]
    rfl
  intro t
  let r := s.iso.symm t
  refine ⟨_,hK r,?_⟩
  exact (project_affine he.nonsingular _ (hz.height_pos hw r).ne').symm

theorem Round.guard (h : Round f p K) (he : Pushes M u f g)
    (hu : act M p+u = 0) (hs : 0 < determinant M*Network.sense f p) :
    Guard g (planeMap M u '' K) ∧
      (∀ q ∈ rim (planeMap M u '' K), vel g q = 0 → det g q < 0) := by
  have hfocus : Node.Focus (jac f p) := by simpa [Node.Focus,determinant_jac,trace_jac] using h.focus
  have hr := rotor_push h.zero hfocus he hu hs
  have hv (q : Plane) : planeMap M u q = act M (q-p) := by
    rw [planeMap,act_sub,eq_neg_of_add_eq_zero_right hu,sub_eq_add_neg]
  have hv' (q : Plane) : vel g (planeMap M u q) = act M (vel f q) := he.forward q
  constructor
  · refine ⟨hr,h.size.image (by unfold planeMap act; fun_prop),?_,?_,?_⟩
    · rintro ⟨q,hq,hh⟩
      rw [hv] at hh
      exact he.act_ne (sub_ne_zero.mpr (fun (h':q=p) => h.outside (h' ▸ hq))) hh
    · rintro _ ⟨q,hq,rfl⟩ hh
      exact (h.through q hq (fun h' => hh (by rw [hv',h',act_zero]))).push he
    intro v hn
    let w := act (inv M) v
    obtain ⟨t,ht,hq⟩ := h.covers (he.inverse.act_ne hn)
    let q := p+t • w
    have hy : planeMap M u q = t • v := by
      rw [hv,show q-p=t • w by unfold q; abel,act_scale,show act M w=v from act_inv _ _ he.nonsingular]
    refine ⟨t,ht,⟨q,hq,hy⟩,?_⟩
    rw [←hy]
    by_cases hh : vel f q = 0
    · right; rw [hv',hh,act_zero]
    left
    unfold spin
    rw [hv',hv,act_wedge]
    exact Node.Pair.Patch.sign_cross (k:=Network.sense f p) (by rwa [mul_comm]) (h.turns _ hq hh)
  rintro _ ⟨⟨q,hq,rfl⟩,_⟩ hz
  change det g (act M q+u) < 0
  rw [(he.eigenvalues _).2]
  exact h.saddle q hq ((frame_zeros he _).mp hz)

end Chambers.Wheel