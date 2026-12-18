import TestRaw261
import ChartRigid261
import HighPack261
import DualNine261

/-! Direct reduction of the two-occupied degree-zero locus
to a rectangular chart. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel Chart
open Offset (Raw)
variable {f g : Coeff} {p q u : Plane} {M : Matrix2}

def Twins (f : Coeff) := ∃ p q, occupied f p ∧ occupied f q ∧ p ≠ q

theorem moves (h : Pushes M u f g) (hp : occupied f p) : occupied g (act M p+u) := by
  rwa [occupied_iff,←h.sizes_eq,←occupied_iff]

theorem Twins.push (h : Twins f) (hm : Pushes M u f g) : Twins g := by
  obtain ⟨p,q,hp,hq,hn⟩ := h
  refine ⟨_,_,moves hm hp,moves hm hq,?_⟩
  intro he
  have := congrArg (act (inv M)) (add_right_cancel he)
  rw [inv_act _ _ hm.nonsingular,inv_act _ _ hm.nonsingular] at this
  exact hn this

theorem Twins.cross (h : Twins f) (hz : f 9 = 0) : f 10 ≠ 0 := by
  intro he
  obtain ⟨p,q,hp,hq,hn⟩ := h
  have hv := opposite hp hq hn
  simp [jac,hz,he] at hv
  exact hv.not_ge (mul_self_nonneg _)

def raw (f : Coeff) : Raw := ⟨f 3,f 4,f 5,f 1,f 2,f 0,f 6⟩
theorem make_raw (h : Rect f) : (raw f).make = f := by
  obtain ⟨a,b,c,d,e⟩ := h
  funext i;fin_cases i <;> simp [raw,Raw.make,a,b,c,d,e]

theorem N_pos (h : Twins f) (hf : f ∈ U) (hr : Rect f) : 0 < (raw f).N := by
  let c := Tests.chart (raw f)
  have he : field f = c.field := (congrArg field (make_raw hr)).symm.trans (Tests.spec _)
  obtain ⟨p,q,hp,hq,hn⟩ := h
  have hu : p ∈ c.field.marks := by rw [←he];exact hp
  have hv : q ∈ c.field.marks := by rw [←he];exact hq
  have ht : c.field.trace p ≠ 0 := by rw [←he,field_trace];exact occupied_trace hf hp
  obtain ⟨w⟩ := FourCycles.Perko.Chart.roots_of_strong hu hv hn ht
  change 0 < c.B*(1+2*c.q)*c.g
  rw [mul_assoc,w.prod]
  linarith only [mul_pos (sq_pos_of_ne_zero w.B_ne) (mul_pos w.hs w.hr)]

theorem one_rect (h : Twins f) (hf : f ∈ U) :
    ∃ M u g, 0 < determinant M ∧ Pushes M u f g ∧ Rect g ∧ JoinedIn U f g := by
  obtain ⟨M,hm,he,hj⟩ := Affine.normalize hf
  let a := change M 0 f
  have hM := change_spec M 0 f hm.ne'
  have ha := (h.push hM).cross he.1
  have hd := shear_direct ha
  have hp : Pushes (shear a) (offset a) a (process a) := change_spec _ _ _ hd.ne'
  exact ⟨_,_,_,by rw [det_comp];exact mul_pos hd hm,hM.comp hp,processed ha he.1,
    hj.trans (joined_change hd _ hj.target_mem)⟩

def gap (f : Coeff) := (f 4)^2+4*(1-f 3)*f 5
def Shape (f : Coeff) := f 3 < 0 ∧ gap f < 0 ∨ 0 < f 3 ∧ f 3 < 1 ∧ 0 < f 5

theorem positive (hf : f ∈ U) (hr : Rect f) (hl : leadingTag f = 0) : 0 < f 3*f 5 := by
  have he : leadResultant f = f 3*f 5 := by simp [leadResultant,Binary.resultant,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2]
  have hk : f 3 ≠ 0 := by
    intro h;apply regular_of_mem hf (1,0) (by simp);simp [hom,h,hr.2.2.1]
  have hc : f 5 ≠ 0 := by
    intro h;apply regular_of_mem hf (0,1) (by simp);simp [hom,h,hr.2.2.2.2]
  rcases lt_or_gt_of_ne (mul_ne_zero hk hc) with h|h
  · change (if leadResultant f < 0 then _ else _) = _ at hl
    rw [he,ite_eq_left h] at hl;split at hl <;> omega
  exact h

theorem gap_neg (hf : f ∈ U) (hr : Rect f) (ht : angularTag f = 1) : gap f < 0 := by
  have hv := delta_ne_zero hf
  have hh : delta f < 0 := by
    rcases lt_or_gt_of_ne hv with h|h
    · exact h
    change (if 0 < delta f then 3 else 1) = 1 at ht
    rw [ite_eq_left h] at ht;omega
  rw [horizontal_delta hr.2.2.1] at hh
  have hu := neg_of_mul_neg_right hh (sq_nonneg _)
  simpa [gap,disc,kappa,beta,hr.2.2.2.1,hr.2.2.2.2] using hu

end Chambers.Binest
