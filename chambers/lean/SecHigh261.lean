import SecRoot261

/-! The sector with nonnegative angular root retracts onto
a graph over the convex base via vertical coefficient paths. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
variable {x u r v w : ℝ} {f : Coeff}

def roof (x u r : ℝ) := |u+x*r|+H x u r ^2+1

theorem Good.raise (h : Good x u r v) (hr : 0≤r) (hv : v≤w) : Good x u r w := by
  have h₁ : A x u r v ≤ A x u r w := by unfold A;linarith only [hv]
  have ha := h.gap.1.trans_le h₁
  have hg := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤4)) hv h.gap.bpos.le
    (mul_nonneg (by norm_num) ha.le)
  refine ⟨h.ang,h.trace,⟨ha,h.gap.2.trans_le hg⟩,h.vol.trans_le ?_⟩
  have hh : 0 ≤ (x+r)+3*r*u := add_nonneg h.trace.le (mul_nonneg (mul_nonneg (by norm_num) hr) h.pos.le)
  unfold E
  linarith only [mul_nonneg hh (sub_nonneg.mpr hv)]

theorem Good.roof (ha : x^2<4*u) (hd : 0<x+r) (hr : 0≤r) : Good x u r (roof x u r) := by
  let v := SecWeak.roof x u r
  have hu : 0<u := by linarith only [ha,sq_nonneg x]
  have hv : 1≤v := by unfold v SecWeak.roof;linarith only [abs_nonneg (u+x*r),sq_nonneg (H x u r)]
  have hh : H x u r ^2 < A x u r v := by unfold A v SecWeak.roof;linarith only [le_abs_self (u+x*r)]
  have hA := (sq_nonneg _).trans_lt hh
  have hb : 0≤3*v-u-x*r := by unfold A at hA;linarith only [hA,hv]
  refine ⟨ha,hd,⟨hA,hh.trans_le ?_⟩,?_⟩
  · change A x u r v ≤ 4*A x u r v*v
    linarith only [mul_le_mul_of_nonneg_left hv hA.le,hA]
  change 0<(x+r)*(1+v)+(3*v-u-x*r)*r*u
  exact add_pos_of_pos_of_nonneg (mul_pos hd (by linarith only [hv])) (mul_nonneg (mul_nonneg hb hr) hu.le)

theorem Good.fiber (h : Good x u r v) (hr : 0≤r) (hv : v≤w) :
    reached f x u r v ↔ reached f x u r w :=
  along (f:=f) (X:=fun _ => x) (T:=fun _ => u) (R:=fun _ => r) (V:=id) hv continuous_const continuous_const continuous_const continuous_id
    (fun _ ht => h.raise hr ht.1)

def base := form 0 1 1 (roof 0 1 1)

theorem Good.upper (h : Good x u r v) (hr : 0≤r) : reached f x u r v ↔ Hopf.approaches f base := by
  have h' := Good.roof h.ang h.trace hr
  have he : reached f x u r v ↔ reached f x u r (SecWeak.roof x u r) :=
    (h.fiber hr (le_max_left _ _)).trans (h'.fiber hr (le_max_right _ _)).symm
  refine he.trans ?_
  let X := fun t : ℝ => t*x
  let T := fun t : ℝ => t*u+(1-t)
  let R := fun t : ℝ => t*r+(1-t)
  let V := fun t : ℝ => SecWeak.roof (X t) (T t) (R t)
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Good (X t) (T t) (R t) (V t) := by
    apply Good.roof
    · unfold X T
      rcases ht.1.eq_or_lt with rfl|hp
      · simp
      have ht' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.1 ht.2) (sq_nonneg x)
      linarith only [mul_lt_mul_of_pos_left h.ang hp,ht',ht.2]
    · unfold X R
      rcases ht.1.eq_or_lt with rfl|hp
      · simp
      linarith only [mul_pos hp h.trace,ht.2]
    exact add_nonneg (mul_nonneg ht.1 hr) (sub_nonneg.mpr ht.2)
  have hc : Continuous V := by unfold V SecWeak.roof H X T R;fun_prop
  have he := along (f:=f) zero_le_one (by unfold X;fun_prop) (by unfold T;fun_prop)
    (by unfold R;fun_prop) hc hh
  simpa [V,X,T,R,reached,base] using he.symm

end Chambers.SecWeak
