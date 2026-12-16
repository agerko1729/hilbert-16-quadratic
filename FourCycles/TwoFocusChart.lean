module

public import FourCycles.ObliqueArcs
public import FourCycles.TwoFocus

@[expose] public section

/-!
# Normalization at two equilibria

The secant between the equilibria fixes the first basis vector. The
linearization at the first one fixes the second vector and the unit of
time. This gives a converse to rigidity on the two-focus chart.
-/

namespace FourCycles
open Perko Retention
noncomputable section

/-- An affine representation can be used in either direction. -/
def Conjugacy.AffineRep.symm {F G : Field} {a : Conjugacy F G} (r : a.AffineRep) :
    a.symm.AffineRep where
  A := r.A.inv
  b := -(r.A.inv.apply r.b)
  regular := by
    have he : r.A.inv.det = 1 / r.A.det := by
      have h := r.regular
      dsimp [Mat.inv,Mat.det] at h ⊢
      field_simp
    rw [he]
    exact one_div_ne_zero r.regular
  eq z := by
    change a.map.symm z = _
    have h : r.A.apply (a.map.symm z) + r.b = z :=
      (r.eq _).symm.trans (a.map.apply_symm_apply z)
    calc
      _ = r.A.inv.apply (r.A.apply (a.map.symm z)) := (r.A.inv_apply r.regular _).symm
      _ = r.A.inv.linear (z - r.b) := by rw [← eq_sub_of_add_eq h]; rfl
      _ = _ := by rw [map_sub,sub_eq_add_neg]; rfl

namespace TwoFocus

/-- The smaller ratio of squared trace to determinant distinguishes the sink.
The inequalities used here are strict at the Shi witness. -/
def Distinguished (F : Field) (a b : Plane) : Prop :=
  a ∈ F.good ∧ b ∈ F.good ∧ F.trace a < 0 ∧
  F.trace a ^ 2 < F.det a ∧ F.det b < F.trace b ^ 2

/-- The chart uses exactly the affine equivalence relation of the
geometric proof, including an arbitrary nonzero constant time factor. -/
def Represents (F : Field) (p : TwoFocus.Params) : Prop :=
  Regular p ∧ ∃ e : Conjugacy (TwoFocus.form p) F, Nonempty e.AffineRep

theorem affine_rigid {p q : TwoFocus.Params} (hp : Regular p) (hq : Regular q)
    {e : Conjugacy (TwoFocus.form p) (TwoFocus.form q)} (r : e.AffineRep) : p = q :=
  (rigid hp hq r.regular e.nz (b := r.b) (fun z => by
    rw [← r.eq]; exact r.velocity z)).1

theorem Represents.unique {F : Field} {p q : TwoFocus.Params}
    (hp : Represents F p) (hq : Represents F q) : p = q := by
  obtain ⟨hr,e,⟨r⟩⟩ := hp
  obtain ⟨hs,f,⟨t⟩⟩ := hq
  exact affine_rigid hr hs (r.trans t.symm)

def cols (u v : Plane) : Mat := ⟨u.1,v.1,u.2,v.2⟩

def halfTrace (F : Field) (a : Plane) := F.trace a / 2

def frequency (F : Field) (a : Plane) := Real.sqrt (F.det a - halfTrace F a ^ 2)

/-- The second column is forced by the chosen rotational linear part. -/
def second (F : Field) (a u : Plane) :=
  (frequency F a)⁻¹ • (halfTrace F a • u - jac F a u)

theorem basis {F : Field} {a : Plane} (ha : a ∈ F.good)
    {u : Plane} (hu : u ≠ 0) :
    let t := halfTrace F a
    let w := frequency F a
    let v := second F a u
    0 < w ∧ (cols u v).det ≠ 0 ∧
      jac F a u = t • u - w • v ∧ jac F a v = w • u + t • v := by
  let t := F.trace a / 2
  have hp : 0 < F.det a - t^2 := by unfold t; linarith only [ha.2]
  let w := Real.sqrt (F.det a - t^2)
  have hw : 0 < w := Real.sqrt_pos.mpr hp
  have he : w^2 = F.det a - t^2 := Real.sq_sqrt hp.le
  let v := w⁻¹ • (t • u - jac F a u)
  have hv : w • v = t • u - jac F a u := smul_inv_smul₀ hw.ne' _
  change 0 < w ∧ (cols u v).det ≠ 0 ∧ jac F a u = t • u - w • v ∧
    jac F a v = w • u + t • v
  refine ⟨hw,?_,by rw [hv]; abel,?_⟩
  · have hd : (cols u v).det = -w⁻¹ * F.rotation a u := by
      dsimp [cols,Mat.det,v,jac,Field.rotation,Poly.tangent]
      ring
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw.ne'))
      (right_ne_zero_of_mul (good_rotation ha hu).ne')
  · have hj : jac F a (jac F a u) = (2*t) • jac F a u - F.det a • u := by
      apply Prod.ext <;> dsimp [jac,t,Field.trace,Field.det] <;> ring
    apply smul_right_injective Plane hw.ne'
    have hlin : w • jac F a v = jac F a (w • v) := by
      apply Prod.ext <;> dsimp [jac] <;> ring
    have hsub : jac F a (t • u - jac F a u) = t • jac F a u - jac F a (jac F a u) := by
      apply Prod.ext <;> dsimp [jac] <;> ring
    dsimp only
    rw [hlin,hv,hsub,hj,smul_add,smul_smul,← sq,he,smul_comm w t,hv]
    apply Prod.ext <;> dsimp <;> ring

def mixed (F : Field) (u v : Plane) :=
  F.quad.eval (u + v) - F.quad.eval u - F.quad.eval v

/-- Expand only the two free quadratic coefficients. The coefficient
of the first square is fixed since both ends of the secant are zeros. -/
private theorem expand {F : Field} {a u : Plane} (ha : F.eval a = 0)
    (hb : F.eval (u + a) = 0) (v z : Plane) :
    F.eval ((cols u v).apply z + a) =
      (z.1 - z.1^2) • jac F a u + z.2 • jac F a v +
      (z.1*z.2) • mixed F u v + z.2^2 • F.quad.eval v := by
  have e : F.eval ((cols u v).apply z + a) =
      (z.1 - z.1^2) • jac F a u + z.2 • jac F a v +
      (z.1*z.2) • mixed F u v + z.2^2 • F.quad.eval v +
      (1-z.1^2) • F.eval a + z.1^2 • F.eval (u+a) := by
    apply Prod.ext <;>
      dsimp [Field.eval,Poly.eval,jac,Poly.dx,Poly.dy,mixed,Field.quad,Poly.quad,cols,Mat.apply] <;>
      ring
  simpa only [ha,hb,smul_zero,add_zero] using e

/-- Recover the five coefficients by pulling back the mixed and
second-square terms and dividing by the angular frequency. -/
def parameters (F : Field) (u v : Plane) (t w : ℝ) : TwoFocus.Params :=
  let pull := fun q => w⁻¹ • (cols u v).inv.apply q
  let x := pull (mixed F u v)
  let y := pull (F.quad.eval v)
  ![t/w,x.1,y.1,x.2,y.2]

def normalize (F : Field) (a b : Plane) : TwoFocus.Params :=
  parameters F (b-a) (second F a (b-a)) (halfTrace F a) (frequency F a)

private theorem transport {F : Field} {a u v : Plane} (ha : F.eval a = 0)
    (hb : F.eval (u + a) = 0) {t w : ℝ} (hw : 0 < w) (hM : (cols u v).det ≠ 0)
    (hu : jac F a u = t • u - w • v) (hv : jac F a v = w • u + t • v) :
    ∀ z, F.eval ((cols u v).apply z + a) =
      w • (cols u v).apply ((TwoFocus.form (parameters F u v t w)).eval z) := by
  let A := cols u v
  let pull := fun q => w⁻¹ • A.inv.linear q
  have h (q : Plane) : w • A.linear (pull q) = q := by
    unfold pull
    rw [map_smul,smul_inv_smul₀ hw.ne']
    exact A.apply_inv hM q
  let x := pull (mixed F u v)
  let y := pull (F.quad.eval v)
  let p : TwoFocus.Params := ![t/w,x.1,y.1,x.2,y.2]
  intro z
  change F.eval ((cols u v).apply z + a) = w • (cols u v).apply ((TwoFocus.form p).eval z)
  have hp : (TwoFocus.form p).eval z =
      ((z.1-z.1^2)*(t/w)+z.2,-(z.1-z.1^2)+z.2*(t/w)) +
      (z.1*z.2) • x + z.2^2 • y := by
    apply Prod.ext <;> simp [TwoFocus.form,Field.eval,Poly.eval,p] <;> ring
  have h₀ (i j : ℝ) :
      w • A.linear (i*(t/w)+j,-i+j*(t/w)) =
      i • (t • u - w • v) + j • (w • u + t • v) := by
    change w • (cols u v).apply _ = _
    apply Prod.ext <;> dsimp [cols,Mat.apply] <;> field_simp <;> ring
  rw [expand ha hb,hu,hv,hp]
  change _ = w • A.linear _
  have hq (r : ℝ) (q : Plane) : w • A.linear (r • pull q) = r • q := by
    rw [map_smul,smul_comm w r,h]
  unfold x y
  rw [map_add,map_add,smul_add w,smul_add w,h₀,hq,hq]

theorem represents_normalize {F : Field} {a b : Plane} (h : Distinguished F a b) :
    Represents F (normalize F a b) := by
  obtain ⟨ha,hb,hs,ha',hb'⟩ := h
  have hne : b ≠ a := fun e => ha'.not_ge (e ▸ hb'.le)
  let v := second F a (b-a)
  let w := frequency F a
  let p := normalize F a b
  obtain ⟨hw,hM,hu,hv⟩ := basis ha (sub_ne_zero.mpr hne)
  let A := cols (b-a) v
  have he : ∀ z, F.eval (A.apply z + a) = w • A.apply ((TwoFocus.form p).eval z) :=
    transport ha.1 (show F.eval (b-a+a) = 0 by simpa using hb.1) hw hM hu hv
  have hz : A.apply 0 + a = a := by rw [show A.apply 0 = 0 from map_zero A.linear,zero_add]
  have ho : A.apply (1,0) + a = b := by
    apply Prod.ext <;> simp [A,cols,Mat.apply]
  have hr : Regular p := by
    obtain ⟨ht,hd⟩ := Mat.trace_det_change (A := A) hM he 0
    obtain ⟨ht',hd'⟩ := Mat.trace_det_change (A := A) hM he (1,0)
    rw [hz,trace_zero] at ht
    rw [hz] at hd
    rw [ho] at ht' hd'
    rw [ht] at hs
    have ht0 : p 0 < 0 := by
      have := neg_of_mul_neg_right hs hw.le
      linarith
    have lift (x y : ℝ) (h : w^2*x < w^2*y) : x < y :=
      lt_of_mul_lt_mul_left h (sq_nonneg w)
    refine ⟨ht0, lift _ _ ?_,lift _ _ ?_,lift _ _ ?_⟩
    · rw [← mul_pow,trace_zero,← ht,← hd]
      exact ha'
    · rw [← mul_pow,← ht',← hd']
      exact hb'
    · rw [← mul_pow,← ht',mul_left_comm,← hd']
      exact hb.2
  let e : Conjugacy (TwoFocus.form p) F :=
    { map := A.affine hM a
      scale := w
      nz := hw.ne'
      df := fun z => (A.affine_deriv hM a z).differentiableAt
      db := A.affine_symm_diff hM a
      velocity := fun z => by rw [(A.affine_deriv hM a z).fderiv]; exact he z }
  exact ⟨hr,e,⟨A,a,hM,fun _ => rfl⟩⟩

/-- Every field satisfying the two strict spectral tests has exactly
one regular parameter vector up to affine conjugacy and time scaling. -/
theorem normal_form {F : Field} {a b : Plane} (h : Distinguished F a b) :
    ∃! p, Represents F p := by
  have hp := represents_normalize h
  exact ⟨_,hp,fun _ hq => hq.unique hp⟩

theorem Regular.distinguished {p : TwoFocus.Params} (hp : Regular p) :
    Distinguished (TwoFocus.form p) 0 (1,0) := by
  refine ⟨by rw [good_pair hp]; simp,by rw [good_pair hp]; simp,?_,hp.2.1,hp.2.2.1⟩
  rw [trace_zero]
  exact mul_neg_of_pos_of_neg (by norm_num) hp.1

end TwoFocus
end
end FourCycles
