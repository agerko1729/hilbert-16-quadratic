import CrowdFocusFrame261
import SecLiftNorm261
/-! The direct secant frame and positive clock. This is the
four-equilibrium version of SecLiftNorm261. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Node.Elliptic Chambers.Affine
open SecWeak (S extract other)
structure Bow (k : Coeff) (s : Plane) : Prop where
  rotor : Wheel.Rotor k
  trace : tr k 0=0
  positive : 0<det k 0
  station : vel k s=0
  saddle : det k s<0
  inf : ¬badInfinity k
  degree : leadingTag k=2
  dir : angularTag k=1

theorem scale_plus {k : Coeff} {c : ℝ} (hc : 0<c) (h : leadingTag k=2) : leadingTag (c • k)=2 := by
  apply Binary.positiveClass_iff.mpr
  have hv := Binary.positiveClass_iff.mp h
  constructor
  · have hn : leadResultant (c • k)=c^4*leadResultant k := by simp [leadResultant,Binary.resultant];ring
    exact hn.trans_lt (mul_neg_of_pos_of_neg (pow_pos hc _) hv.1)
  have hn (x y z a b d : ℝ) : Binary.orient (c*x) (c*y) (c*z) (c*a) (c*b) (c*d)=c^2*Binary.orient x y z a b d := by unfold Binary.orient;ring
  exact (mul_pos (sq_pos_of_pos hc) hv.2).trans_eq (hn ..).symm

theorem Bow.framed {k : Coeff} {p : Plane} (hk : Bow k p) :
    ∃ (a b h d c : ℝ) (M : Matrix2),0<a ∧
      delta (S a b h d)<0 ∧ leadingTag (S a b h d)=2 ∧ 0<c ∧ 0<determinant M ∧
      act M p=(1,0) ∧ Pushes M 0 (c • k) (S a b h d) := by
  have hp : p≠0 := fun he=>hk.positive.not_gt (he ▸ hk.saddle)
  have hv := hk.station
  let c := (Real.sqrt (det k 0))⁻¹
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr hk.positive)
  let w := c • k
  have we (x : Plane) : vel w x=c • vel k x := smul_hom _ _ _ _
  have h₀ : vel w 0=0 := by simp [we,hk.rotor.base]
  have h₁ : vel w p=0 := by simp [we,hv]
  have wt : tr w 0=0 := by rw [show w=c • k from rfl,smul_tr,hk.trace,mul_zero]
  have wd : det w 0=1 := by
    rw [show w=c • k from rfl,smul_det]
    unfold c
    rw [inv_pow,Real.sq_sqrt hk.positive.le,inv_mul_cancel₀ hk.positive.ne']
  have wi : ¬badInfinity w := by
    intro hi
    have he := scale_badInfinity c⁻¹ hi
    rw [show w=c • k from rfl,inv_smul_smul₀ hc.ne'] at he
    exact hk.inf he
  let A : Matrix2 := (p,act (jac w 0) p)
  have hA : 0<determinant A := by
    rw [show determinant A=c*Wheel.initial k p by simp [A,w,determinant,Wheel.initial,act,jac,wedge];ring]
    exact mul_pos hc (hk.rotor.rot p hp)
  let M := inv A
  have hM : 0<determinant M := det_inv_pos hA
  let g := change M 0 w
  have he : Pushes M 0 w g := change_spec _ _ _ hM.ne'
  have hx : act M p=(1,0) := by
    rw [show p=act A (1,0) by simp [act,A]]
    exact inv_act _ _ hA.ne'
  have hy : act M (act (jac w 0) p)=(0,1) := by
    rw [show act (jac w 0) p=act A (0,1) by simp [act,A]]
    exact inv_act _ _ hA.ne'
  have hz : vel g 0=0 := by simpa [act_zero,h₀] using he.forward 0
  have hp' : vel g (1,0)=0 := by simpa [hx,h₁,act_zero] using he.forward p
  have hh : act (jac g 0) (1,0)=(0,1) := by
    have e := congrArg (fun B => act B p) (he.derivative 0)
    simpa only [act_zero,add_zero,act_comp,hx,hy] using e
  have ht := he.eigenvalues 0
  rw [act_zero,add_zero,wt,wd] at ht
  obtain ⟨a,b,h,d,hg⟩ := SecWeak.extract hz hp' hh ht.1 ht.2
  have hi : ¬badInfinity g := fun hi => wi (he.inverse.infinity hi)
  have ha : 0<a := by
    have hdet := (he.eigenvalues p).2
    rw [hx,add_zero,hg,(SecWeak.other ..).2.2,show w=c • k from rfl,smul_det] at hdet
    exact neg_neg_iff_pos.mp (hdet.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hk.saddle))

  have hu : angularTag w=1 := by
    have hh : delta w=c^4 * delta k := by simp [delta,Binary.delta,w];ring
    exact ite_eq_right (hh.trans_lt (mul_neg_of_pos_of_neg (pow_pos hc _) (delta_negative hk.inf hk.dir))).not_gt
  have hh' := direct_tags he wi hM
  rw [hg] at hh' hi he
  exact ⟨_,_,_,_,_,_,ha,delta_negative hi (hh'.2.symm.trans hu),
    hh'.1.symm.trans (scale_plus hc hk.degree),hc,hM,hx,he⟩

theorem Endpoint.bow {k : Coeff} {a b : ℝ} {s : Plane} (h : Endpoint k a b s) : Bow k s :=
  ⟨h.rotor,h.trace,h.active.det,h.station,h.saddle,h.inf,h.degree,h.dir⟩

theorem Bow.normalize {k f : Coeff} {p : Plane} (h : Bow k p) (hk : Hopf.approaches f k) :
    ∃ (P : SecPair.Base) (c : ℝ) (M : Matrix2),Lobe P ∧ Hopf.approaches f P.W ∧
      0<c ∧ 0<determinant M ∧ act M p=(1,0) ∧ Pushes M 0 (c • k) P.W := by
  obtain ⟨a,b,h,d,c,M,ha,hi,hl,hc,hd,hm,he⟩ := h.framed
  obtain ⟨P,hP,hW⟩ := Crowd.root ha hi hl
  rw [←hW] at he
  exact ⟨_,_,_,hP,by rw [he.unique (change_spec _ _ _ hd.ne')];exact (hk.scale hc).direct hd,hc,hd,hm,he⟩
end Chambers.Fence.Crowd
