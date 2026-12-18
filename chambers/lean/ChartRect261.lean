import ChartLocal261

/-! A hyperbola for the transverse nullcline. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {p : Plane}

def Rect (f : Coeff) :=
  f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 1 ∧ f 11 = 0
def Either (f : Coeff) :=
  (0 < f 3 ∧ f 3 < 1 ∧ 0 < f 5) ∨ (1 < f 3 ∧ f 5 < 0)
def Form (f : Coeff) := Rect f ∧ Either f

theorem Rect.transverse (h : Rect f) (p : Plane) : (vel f p).2 = p.1*p.2 + f 6 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp [vel,hom,h1,h2,h3,h4,h5]; ring

theorem rectangular {a : ℝ} (h : ∀ p : Plane, (vel f p).2 = p.1*p.2+a) : Rect f := by
  have h0 := h (0,0)
  have h1 := h (0,1)
  have h2 := h (0,-1)
  have h3 := h (1,0)
  have h4 := h (-1,0)
  have h5 := h (1,1)
  simp [vel,hom] at h0 h1 h2 h3 h4 h5
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h3,h4,h5]

def shear (f : Coeff) : Matrix2 := ((f 10,0),(f 11,f 10))
def offset (f : Coeff) : Plane := (f 8-f 7*f 11/f 10,f 7)
def process (f : Coeff) := change (shear f) (offset f) f

theorem shear_direct (hs : f 10 ≠ 0) : 0 < determinant (shear f) := by
  simpa [determinant,wedge,shear] using mul_self_pos.mpr hs

theorem processed (hs : f 10 ≠ 0) (hz : f 9 = 0) : Rect (process f) := by
  have hp : Pushes (shear f) (offset f) f (process f) :=
    change_spec _ _ _ (shear_direct hs).ne'
  refine rectangular (a := f 10*f 6-f 7*(offset f).1) (fun q => ?_)
  let p := act (inv (shear f)) (q-offset f)
  have he : act (shear f) p + offset f = q := by
    unfold p; rw [act_inv _ _ hp.nonsingular, sub_add_cancel]
  rw [←he,hp.forward]
  simp [vel,hom,act,shear,offset,hz]
  field_simp
  ring

theorem sides (h : AngularNormal (-1) f) (hd : Distinguished f) :
    0 < f 3*f 10 ∧ (f 11)^2 < (f 10)^2 := by
  obtain ⟨hr,hl⟩ := rotated h
  obtain ⟨ha,hb⟩ := hd
  rw [hr] at ha
  rw [hl] at hb
  rw [h.2.1,h.2.2.1]
  have hp : 0 < (f 3+1+f 4)*(f 3+1-f 4) := by
    rcases mul_neg_iff.mp ha with ha|ha <;> rcases mul_neg_iff.mp hb with hb|hb
    all_goals first | exact mul_pos (by linarith only [ha.2]) (by linarith only [hb.2]) |
      exact mul_pos_of_neg_of_neg (by linarith only [ha.2]) (by linarith only [hb.2]) |
      linarith only [ha.1,hb.1]
  constructor <;> linarith only [ha,hb,hp]

theorem form_processed (h : AngularNormal (-1) f) (hd : Distinguished f) :
    Form (process f) := by
  let g := process f
  obtain ⟨hs,hb⟩ := sides h hd
  have hn : f 10 ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hp : Pushes (shear f) (offset f) f g := change_spec _ _ _ (shear_direct hn).ne'
  have he : g 3 * f 10 = f 3 := by
    apply mul_left_cancel₀ hn
    have he := congrArg Prod.fst (hp.boundary (1,0))
    simp [shear,act,hom,h.1] at he
    linear_combination he
  have he' : g 5 * (f 10)^3 = (f 10)^2-(f 11)^2 := by
    apply mul_left_cancel₀ hn
    have he' := congrArg Prod.fst (hp.boundary (-f 11,f 10))
    simp [shear,act,hom,h.1,h.2.1,h.2.2.1,h.2.2.2] at he'
    rw [h.2.1,h.2.2.1]
    linear_combination he'
  refine ⟨processed hn h.1,?_⟩
  change Either g
  rcases mul_pos_iff.mp hs with ha|ha
  · left
    have hh := pow_pos ha.2 3
    refine ⟨pos_of_mul_pos_left (he.symm ▸ ha.1) ha.2.le,?_,?_⟩
    · apply lt_of_mul_lt_mul_right _ ha.2.le
      linarith only [he,h.2.1]
    exact pos_of_mul_pos_left (he'.symm ▸ sub_pos.mpr hb) hh.le
  right
  have hh : f 10^3 < 0 := by
    rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) ha.2
  constructor
  · by_contra! hy
    linarith only [he,h.2.1,mul_le_mul_of_nonpos_right hy ha.2.le]
  exact neg_of_mul_pos_left (he'.symm ▸ sub_pos.mpr hb) hh.le

def transform (f : Coeff) := process (angular f)

theorem form (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    Form (transform f) :=
  form_processed (frame_spec hf ht hl).normal (frame_spec hf ht hl).odd

theorem transform_contAt (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    ContinuousAt transform f := by
  have ha := angular_contAt hf ht hl
  have he := frame_spec hf ht hl
  have hn : angular f 10 ≠ 0 := right_ne_zero_of_mul (sides he.normal he.odd).1.ne'
  have hh (i : Fin 12) : ContinuousAt (fun g => angular g i) f :=
    (continuous_apply i).continuousAt.comp ha
  apply change_contAt (M := fun f => shear (angular f)) (v := fun f => offset (angular f))
    _ _ ha (shear_direct hn).ne'
  · exact ((hh 10).prodMk continuousAt_const).prodMk ((hh 11).prodMk (hh 10))
  exact ((hh 8).sub (((hh 7).mul (hh 11)).div (hh 10) hn)).prodMk (hh 7)

theorem normalize (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    ∃ M u, 0 < determinant M ∧ Pushes M u f (transform f) ∧ JoinedIn U f (transform f) := by
  have h := frame_spec hf ht hl
  have hn : angular f 10 ≠ 0 := right_ne_zero_of_mul (sides h.normal h.odd).1.ne'
  have hs := shear_direct hn
  have he : Pushes (frame f) 0 f (angular f) := change_spec _ _ _ h.direct.ne'
  have hp : Pushes (shear (angular f)) (offset (angular f)) (angular f) (transform f) :=
    change_spec _ _ _ hs.ne'
  exact ⟨_,_,by rw [det_comp]; exact mul_pos hs h.direct,he.comp hp,
    (joined_change h.direct 0 hf).trans (joined_change hs _ (he.regular.mpr hf))⟩

end Chambers.Chart
