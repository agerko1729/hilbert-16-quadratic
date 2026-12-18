import SecNormalize261

/-! Secant normalization retaining the frame and clock
for conjugating an entire rotation interval. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
open Node.Elliptic Chambers.Affine

def clock (k : Coeff) := (Real.sqrt (det k 0))⁻¹
def axis (k : Coeff) (p : Plane) : Matrix2 := (p,act (jac (clock k • k) 0) p)
def snap (k : Coeff) (p : Plane) := change (inv (axis k p)) 0 (clock k • k)

theorem framed_at {k : Coeff} (hk : Weak k) {p : Plane} (hp : p≠0) (hv : vel k p=0)
    (hall : ∀ x,vel k x=0→x=0∨x=p) :
    0<clock k ∧ 0<determinant (axis k p) ∧ ∃ a b h d,Gap a b h ∧ snap k p=S a b h d := by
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
  rw [hg] at hi hs
  exact ⟨hc,hA,a,b,h,d,gap_of_zeros ha (leading_of_good_infinity hi) hs,hg⟩

theorem framed {k : Coeff} (hk : Weak k) :
    ∃ (a b h d c : ℝ) (M : Matrix2), Gap a b h ∧
      0<c ∧ 0<determinant M ∧ Pushes M 0 (c • k) (S a b h d) := by
  obtain ⟨p,hp,hv,hall⟩ := hk.saddle
  obtain ⟨hc,hA,a,b,h,d,hg,he⟩ := framed_at hk hp hv hall
  have hm := det_inv_pos hA
  refine ⟨a,b,h,d,clock k,inv (axis k p),hg,hc,hm,?_⟩
  rw [←he]
  exact change_spec _ _ _ hm.ne'

end Chambers.SecWeak
