import BautinForm261

/-! Algebraic coordinates for a marked weak quadratic focus.
The field is reconstructed from the mark, frequency, triangular
linear frame, and six oscillator coefficients. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open FourCycles.Confinement (freq ZeroTrace)
open FourCycles.Focus.General (Quad wave frame back quarter R K poly original mode_spec shape shape_wave)
abbrev osc (f : Coeff) (p : Plane) := FourCycles.Focus.General.mode (field f) p
variable {a p x : Plane} {f g : Coeff} {r k w : ℝ} {M : Matrix2} {C : Quad}

def core (w : ℝ) (C : Quad) : Coeff := ![0,0,-w,C.p,C.q,C.r,0,w,0,C.u,C.v,C.w]
def mat (r k : ℝ) : Matrix2 := ((1,0),(r,k))
def build (p : Plane) (r k w : ℝ) (C : Quad) := change (inv (mat r k)) p (core w C)
def good (f : Coeff) := ¬badInfinity f ∧ SimpleZeros f

theorem push_good (h : Pushes M p f g) (hf : good f) : good g := by
  refine ⟨fun he => hf.1 (h.inverse.infinity he),?_⟩
  intro q hq
  have he := h.inverse.forward q
  rw [show vel g q=0 from hq,act_zero] at he
  exact (h.inverse.eigenvalues q).2.symm.trans_ne (hf.2 _ he)

theorem push_iff (h : Pushes M p f g) : good g ↔ good f :=
  ⟨push_good h.inverse,push_good h⟩

theorem smul_good (hw : w ≠ 0) (hf : good f) : good (w • f) := by
  refine ⟨?_,?_⟩
  · intro h; exact hf.1 (by simpa [hw] using scale_badInfinity w⁻¹ h)
  intro x hx
  have he : vel f x = 0 := by
    change hom (w • f) x 1 = 0 at hx
    rw [smul_hom] at hx
    exact (smul_eq_zero.mp hx).resolve_left hw
  rw [smul_det]
  exact mul_ne_zero (pow_ne_zero 2 hw) (hf.2 x he)

theorem smul_iff (hw : w ≠ 0) : good (w • f) ↔ good f :=
  ⟨fun hg => by simpa [hw] using smul_good (inv_ne_zero hw) hg,smul_good hw⟩

theorem mat_det (r k : ℝ) : determinant (mat r k) = k := by simp [determinant,wedge,mat]

theorem core_origin (w : ℝ) (C : Quad) : vel (core w C) 0 = 0 ∧ tr (core w C) 0 = 0 ∧
    det (core w C) 0 = w^2 := by simp [core,vel,hom,tr,det,pow_two]

theorem core_motion (w : ℝ) (C : Quad) (q : Space) :
    pairH (core w C) q = q.2 • w • perp q.1 + wave C q.1 := by
  ext <;> simp [pairH,hom,core,wave,perp] <;> ring

theorem build_spec (hk : k ≠ 0) : Pushes (inv (mat r k)) p (core w C) (build p r k w C) :=
  change_spec _ _ _ (inv_nondegenerate _ (by rwa [mat_det]))

theorem frame_spec (f : Coeff) (p q : Plane) :
    act (mat (R (field f) p) (K (field f) p)) q = frame (field f) p q := by
  simp [act,mat,frame]

theorem back_spec (hk : K (field f) p ≠ 0) (q : Plane) :
    act (inv (mat (R (field f) p) (K (field f) p))) q = back (field f) p q := by
  rw [inv,mat_det]
  ext <;> simp [adj,act,mat,back,hk] <;> ring

theorem lin_spec (f : Coeff) (p q : Plane) :
    Sense.L f p q = FourCycles.Retention.jac (field f) p q := by
  ext <;> simp [Sense.L,act,jac,FourCycles.Retention.jac,field,FourCycles.Poly.dx,FourCycles.Poly.dy] <;> ring

theorem quad_spec (f : Coeff) (q : Plane) : Sense.Q f q = wave (original (field f)) q := by
  simp [Sense.Q,hom,wave,original,field]

theorem recover (hz : vel f p=0) (h : ZeroTrace (field f) p) :
    build p (R (field f) p) (K (field f) p) (freq (field f) p) (osc f p) = f := by
  have hk : K (field f) p ≠ 0 := div_ne_zero h.wpos.ne' h.ynz
  let M := mat (R (field f) p) (K (field f) p)
  have hm : determinant M ≠ 0 := (mat_det _ _).trans_ne hk
  apply (build_spec (p:=p) (r:=R (field f) p) (w:=freq (field f) p) (C:=osc f p) hk).unique
  refine ⟨inv_nondegenerate M hm,?_⟩
  intro q
  apply (show Injective (act M) from (show LeftInverse (act (inv M)) (act M) from fun x => inv_act M x hm).injective)
  rw [act_inv _ _ hm,core_motion]
  have hh : Sense.vector p (extFrame (inv M) p q) = back (field f) p q.1 := by
    rw [Sense.vector,ext_apply]
    simp [M,back_spec hk]
  rw [pairH,Sense.homogeneous hz,hh,act_add,act_scale,lin_spec,quad_spec]
  rw [show (extFrame (inv M) p q).2=q.2 by simp [ext_apply]]
  rw [frame_spec,frame_spec,quarter h,FourCycles.Focus.General.invert' h,mode_spec]
  rfl

theorem shape_spec (h : Pushes (inv (mat r k)) p (core w C) f)
    (hw : 0 < w) (hk : k ≠ 0) :
    vel f p=0 ∧ tr f p=0 ∧ det f p=w^2 ∧ (jac f p).1.2=w/k ∧
      R (field f) p=r ∧ K (field f) p=k ∧ freq (field f) p=w ∧ osc f p=C := by
  let M := mat r k
  have hm : determinant M ≠ 0 := (mat_det _ _).trans_ne hk
  obtain ⟨hc,ht,hd⟩ := core_origin w C
  have hz := h.forward 0
  have hue := h.eigenvalues 0
  rw [act_zero,zero_add,hc,act_zero] at hz
  rw [act_zero,zero_add,ht,hd] at hue
  have hfr : freq (field f) p = w := by rw [freq,field_det,hue.2,Real.sqrt_sq hw.le]
  have hj := congrArg Prod.fst (h.derivative 0)
  rw [act_zero,zero_add] at hj
  have hmat : (inv (mat r k)).1 = (1,0) := by simp [inv,mat,determinant,wedge,adj,hk]
  have hcj : (jac (core w C) 0).1 = (0,w) := by simp [jac,core]
  change act (jac f p) _ = act (inv (mat r k)) _ at hj
  rw [hmat,hcj,inv,mat_det] at hj
  have h₁ : (jac f p).1 = (-r*w/k,w/k) := by
    simp [act,adj,mat] at hj
    rw [hj]; ext <;> dsimp <;> ring
  have hx : (field f).X.dx p = -r*w/k := by
    simpa [field,jac,FourCycles.Poly.dx,add_assoc,add_comm,add_left_comm] using congrArg Prod.fst h₁
  have hy : (field f).Y.dx p = w/k := by
    simpa [field,jac,FourCycles.Poly.dx,add_assoc,add_comm,add_left_comm] using congrArg Prod.snd h₁
  have hr : R (field f) p = r := by rw [R,hx,hy]; field_simp
  have he : K (field f) p = k := by rw [K,hfr,hy]; field_simp
  refine ⟨hz,hue.1,hue.2,congrArg Prod.snd h₁,hr,he,hfr,?_⟩
  have hpoly (z) : wave (osc f p) z = wave C z := by
    rw [mode_spec,poly,←frame_spec,←quad_spec,←back_spec (he.trans_ne hk),hr,he,Sense.Q,
      h.boundary,act_inv _ _ hm]
    simpa [pairH] using core_motion w C (z,0)
  simpa [shape_wave] using congrArg shape (funext hpoly)

end Chambers.Bautin
