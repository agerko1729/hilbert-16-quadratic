import SecMove261

/-! Put the two equilibria at (0,0),(1,0) and the weak
linearization in unit rotation form. A zero of the radial
quadratic would give a third zero in the projective plane. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
open Chambers.Affine Node.Elliptic
variable {f g k : Coeff} {a b h d : ℝ}

theorem gap_of_zeros (ha : 0<a) (hl : LeadingRegular (S a b h d))
    (hs : ∀ p, vel (S a b h d) p=0 → p=0 ∨ p=(1,0)) : Gap a b h := by
  refine ⟨ha,?_⟩
  by_contra! hm
  let t := Real.sqrt (h^2-4*a*b)
  have ht : t^2=h^2-4*a*b := Real.sq_sqrt (sub_nonneg.mpr hm)
  let x := (t-h)/(2*a)
  have hx : a*x^2+h*x+b=0 := by
    unfold x;field_simp;nlinarith only [ht]
  let w := (1-a)*x+d-h
  have he : hom (S a b h d) (x,1) w=0 := by
    ext <;> simp [hom,S,w] <;> linarith only [hx]
  by_cases hn : w=0
  · rw [hn] at he
    exact hl (x,1) (by simp) he
  have hv : vel (S a b h d) (x/w,1/w)=0 := by
    have hh : w^2 • vel (S a b h d) (x/w,1/w)=hom (S a b h d) (x,1) w := by
      ext <;> simp [vel,hom] <;> field_simp
    rw [he] at hh
    exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hn)
  rcases hs _ hv with h|h <;> exact (one_div_ne_zero hn) (congrArg Prod.snd h)

theorem extract (hz : vel g 0=0) (hp : vel g (1,0)=0)
    (h : act (jac g 0) (1,0)=(0,1)) (ht : tr g 0=0) (hd : det g 0=1) :
    ∃ a b h d, g=S a b h d := by
  simp [vel,hom,Prod.ext_iff] at hz hp
  simp [act,jac,Prod.ext_iff] at h
  simp [tr,h.1] at ht
  simp [det,h.1,h.2] at hd
  refine ⟨1-g 4,-g 11,-g 10-g 5,-g 10,?_⟩
  ext i;fin_cases i <;> simp [S] <;> linarith

theorem normalized (hk : Weak k) (hf : Hopf.approaches f k) :
    ∃ a b h d, Gap a b h ∧ delta (S a b h d)<0 ∧ Hopf.approaches f (S a b h d) := by
  obtain ⟨p,hp,hv,hall⟩ := hk.saddle
  let c := (Real.sqrt (det k 0))⁻¹
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr hk.sole.2.1)
  let w := c • k
  have we (x : Plane) : vel w x=c • vel k x := smul_hom _ _ _ _
  have h₀ : vel w 0=0 := by simp [we,hk.sole.1]
  have h₁ : vel w p=0 := by simp [we,hv]
  have wt : tr w 0=0 := by rw [show w=c • k from rfl,smul_tr,hk.trace,mul_zero]
  have wd : det w 0=1 := by
    rw [show w=c • k from rfl,smul_det]
    unfold c
    rw [inv_pow,Real.sq_sqrt hk.sole.2.1.le,inv_mul_cancel₀ hk.sole.2.1.ne']
  have wi : ¬badInfinity w := by
    intro hi
    have he := scale_badInfinity c⁻¹ hi
    rw [show w=c • k from rfl,inv_smul_smul₀ hc.ne'] at he
    exact hk.inf he
  have wu : angularTag w=1 := by
    have hh : delta w=c^4 * delta k := by simp [delta,Binary.delta,w];ring
    have hn : delta w<0 := hh.trans_lt (mul_neg_of_pos_of_neg (pow_pos hc _) (delta_negative hk.inf hk.unique))
    exact ite_eq_right hn.not_gt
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
  obtain ⟨a,b,h,d,hg⟩ := extract hz hp' hh ht.1 ht.2
  have hi : ¬badInfinity g := fun hi => wi (he.inverse.infinity hi)
  have hu := delta_negative hi ((direct_tags he wi hM).2.symm.trans wu)
  have hj : Hopf.approaches f g := (hf.scale hc).direct hM
  have ha : 0<a := by
    have hdet := (he.eigenvalues p).2
    rw [hx,add_zero,hg,(other ..).2.2,show w=c • k from rfl,smul_det] at hdet
    exact neg_neg_iff_pos.mp (hdet.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) (hk.sole.2.2 p hv hp)))
  have hs (x : Plane) (hv : vel g x=0) : x=0 ∨ x=(1,0) := by
    let y := act (inv M) x
    have hxy : act M y=x := act_inv _ _ hM.ne'
    have hv' : vel w y=0 := by
      rw [←inv_act M (vel w y) hM.ne',←he.forward,hxy,add_zero,hv,act_zero]
    rw [we,smul_eq_zero] at hv'
    rcases hall y (hv'.resolve_left hc.ne') with h|h
    · left;rw [←hxy,h,act_zero]
    right;rw [←hxy,h,hx]
  rw [hg] at hi hu hj hs
  exact ⟨a,b,h,d,gap_of_zeros ha (leading_of_good_infinity hi) hs,hu,hj⟩

end Chambers.SecWeak
