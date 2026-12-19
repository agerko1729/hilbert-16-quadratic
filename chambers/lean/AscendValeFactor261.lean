import AscendValePoints261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

open Focused (strength)
def product (p : Params) := FourCycles.Focus.General.phase (Focused.a p) (Focused.b p) (Focused.u p) (Focused.v p)
def small (p : Params) := Hopf.pref (anchor p) 2*p.A/(8*(omega p)^3)
def large (p : Params) := Hopf.pref (anchor p) 4*strength p*product p/192

theorem terms (h : Mark p) (hs : Septic p) : 0<small p ∧ 0<large p := by
  have ha := h.range.1
  have ht := h.freq_pos
  have hu : 0<product p := h.phase_pos hs.1
  have h₁ := Hopf.pref_pos (anchor p) 2 (point_trace h)
  have h₂ := Hopf.pref_pos (anchor p) 4 (point_trace h)
  unfold small large
  rw [hs.2]
  exact ⟨by positivity,by positivity⟩

theorem factors (h : Mark p) :
    ContinuousAt (fun z => small (form z)) (code p) ∧ ContinuousAt (fun z => large (form z)) (code p) := by
  have hv : ContinuousAt (fun z=>anchor (form z)) (code p) :=
    (model_cont (v:=code p) h.toArea.toIndex).prodMk (vertex_good (v:=code p) h.bank).continuousAt
  have ho : ContinuousAt (fun z=>omega (form z)) (code p) := by
    have ht := (Zeros.det_continuous.continuousAt.comp hv).sqrt
    simpa only [Function.comp_def,anchor,←field_det,model_field,omega,FourCycles.Confinement.freq] using ht
  have hw : 0<omega (form (code p)) := h.freq_pos
  have ht (n : ℕ) : ContinuousAt (fun z=>Hopf.pref (anchor (form z)) n) (code p) := by
    simp only [Hopf.pref,anchor,model_field,FourCycles.Confinement.turnTime]
    change ContinuousAt (fun z=>2*Real.pi/omega (form z)*(omega (form z)/omega (form z)^n)) (code p)
    fun_prop (disch := positivity)
  have hq : ContinuousAt (fun z=> (form z).q) (code p) := continuousAt_fst.fst
  have hA : ContinuousAt (fun z=> (form z).A) (code p) := continuousAt_snd.fst
  have hc := ht 2
  have hd := ht 4
  have he : 0<1+2*(form (code p)).q := h.bank
  have hi : 0<(form (code p)).A := h.toArea.pos
  constructor
  · unfold small;fun_prop (disch := positivity)
  simp only [large,product,FourCycles.Focus.General.phase,Focused.a,Focused.b,Focused.u,Focused.v,Params.t,strength]
  fun_prop (disch := positivity)

theorem small_scale (h : Mark p) :
    Hopf.pref (anchor p) 2*D4 (mode (field (model p)) (vertex p))=Shelf.grade p*small p := by
  have ht := h.first
  rw [←h.grade,Hopf.first] at ht
  unfold small
  have := h.freq_pos
  field_simp
  linear_combination (Hopf.pref (anchor p) 2)*ht

theorem large_scale (h : Mark p) (he : Hopf.first (model p) (vertex p)=0) :
    Hopf.pref (anchor p) 4*Hopf.second (model p) (vertex p)=(5-strength p)*large p := by
  unfold large product
  rw [Hopf.second,model_field,h.oscillator,h.sliced he,FourCycles.Focus.General.D6_slice]
  ring

end Chambers.Ascend.Basin.Vale
