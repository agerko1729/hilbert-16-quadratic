/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import BeaconClose261
import StrandRefEndpointVariation261

/-! Adjoint integrals for horizontal quadratic perturbations of the rectangular chart. -/
open FourCycles Set Filter MeasureTheory ChamberBranches ChamberPressure
open ChamberActualClock (Equates)
open ChamberLoopBarrier (r mass first)
open ChamberResponse (actionA deltaA xpos fieldx vanishes)
open scoped Topology
noncomputable section
namespace BeaconForce
open ChamberTimeIntegral (trace trace_deriv det Arc closed homoclinic_solo)
open Chambers.Rock.Beacon (blend load)
variable {p : Params} {l u a b k t : ℝ} {f : Branch} {z : ℝ → Plane} {w : ℝ → ℝ}

structure Column where
  C : ℝ
  e : ℝ
  j : ℝ
def word (c : Column) (y : ℝ) := c.C*y^2+c.e*y+c.j
def perturb (_p : Params) (c : Column) (x : Plane) : Plane :=
  (word c x.2,0)
def clock (p : Params) (z : ℝ → Plane) (a : ℝ) (c : Column) (t : ℝ) :=
  trace p z a t*det (perturb p c (z t)) (p.field.eval (z t))
def row (p : Params) (f : Branch) (c : Column) (y : ℝ) :=
  r p.q y*f.H y*word c y
theorem along (he : Equates p f z a t k) (c : Column) :
    (p.field.eval (z t)).2*row p f c (z t).2=k*clock p z a c t := by
  unfold row clock trace perturb det
  rw [he.2]
  ring
theorem change_row {j : ℝ} {s : Set ℝ} (h : Arc p f z a k j l u s)
    (hz : p.field.Solution z) (_hl : 0 < l) (hk : 0 < k) (hj : j ≠ 0)
    {c : Column} (hf : IntegrableOn (row p f c) (Ioo l u)) :
    IntegrableOn (clock p z a c) s ∧
      (∫ y in Ioo l u, row p f c y)=j*k*(∫ t in s, clock p z a c t) := by
  let Y := fun t => (z t).2
  let V := fun t => (p.field.eval (z t)).2
  have hd : ∀ t ∈ s, HasDerivWithinAt Y (V t) s t := fun t _ => (show HasDerivAt Y (V t) t from (hz t).snd).hasDerivWithinAt
  have hs : Y '' s=Ioo l u := h.image
  have hc : EqOn (fun t => |V t| • row p f c (Y t)) (fun t => j*k*clock p z a c t) s := by
    intro t ht
    have hy : (z t).2 ∈ Ioo l u := hs ▸ mem_image_of_mem _ ht
    simp only [V,Y,smul_eq_mul,h.sign _ ht,mul_assoc,along (h.reads _ ht) c]
  have hm := (integrableOn_image_iff_integrableOn_abs_deriv_smul h.measurable hd h.inj (row p f c)).mp
    (by rwa [hs])
  have hi := hm.congr_fun hc h.measurable
  constructor
  · have he := hi.div_const (j*k)
    simpa only [mul_div_cancel_left₀ _ (mul_ne_zero hj hk.ne')] using! he
  rw [←hs,integral_image_eq_integral_abs_deriv_smul h.measurable hd h.inj,setIntegral_congr_fun h.measurable hc,
    integral_const_mul]

variable (B : Bundle p w l u b) (hp : -1 < p.q) (c : Column)

include hp in
theorem pair : IntegrableOn (row p B.f c) (Ioo l u) ∧ IntegrableOn (row p B.g c) (Ioo l u) := by
  have hg : ContinuousOn (word c) (Icc l u) := by unfold word;fun_prop
  have H (f:Branch) (hi:IntegrableOn (ChamberTimeIntegral.row p f ChamberTimeIntegral.jDir) (Ioo l u)):
      IntegrableOn (row p f c) (Ioo l u):=by
    have h:=hi.mul_continuousOn_of_subset hg measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
    refine h.congr_fun ?_ measurableSet_Ioo
    intro y _
    simp [row,ChamberTimeIntegral.row,ChamberTimeIntegral.jDir]
  obtain ⟨hf,hg⟩:=ChamberTimeIntegral.pair B hp ChamberTimeIntegral.jDir
  exact ⟨H _ hf,H _ hg⟩

include hp in
theorem integral :
    (∫ y in Ioo l u, row p B.f c y)-(∫ y in Ioo l u, row p B.g c y)=load p.q w (word c) := by
  obtain ⟨hf,hg⟩ := pair B hp c
  have he (y : ℝ) : row p B.f c y-row p B.g c y=blend p.q w (word c) y := by
    unfold row blend mass
    rw [←congrFun B.same y]
    unfold E; ring
  rw [←integral_sub hf hg]
  simp_rw [he]
  have hz (y : ℝ) (hy : y ∈ Ioi 0 \ Ioo l u) : blend p.q w (word c) y=0 := by
    rw [←he]
    simp only [row,B.rise.outside _ hy.2,B.fall.outside _ hy.2,mul_zero,zero_mul,sub_self]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioo l u ⊆ Ioi 0 from fun _ h => B.lo.trans h.1) hz).symm

include hp in
theorem sum {s t : Set ℝ} (hz : p.field.Solution z) (hk : 0 < k)
    (h₀ : Arc p B.f z a k 1 l u s) (h₁ : Arc p B.g z a k (-1) l u t) :
    IntegrableOn (clock p z a c) s ∧ IntegrableOn (clock p z a c) t ∧
    k*((∫ y in s, clock p z a c y)+(∫ y in t, clock p z a c y))=
      load p.q w (word c) := by
  obtain ⟨hf,hg⟩ := pair B hp c
  obtain ⟨hu,he⟩ := change_row h₀ hz B.lo hk (by norm_num) hf
  obtain ⟨hv,hd⟩ := change_row h₁ hz B.lo hk (by norm_num) hg
  refine ⟨hu,hv,?_⟩
  rw [←integral B hp c,he,hd]
  ring
variable {Γ : Orbit} {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {s₀ : ℝ}
theorem clock_cont (hz : p.field.Solution z) (a : ℝ) (d : Column) : Continuous (clock p z a d) := by
  have he : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)
  have hf : Continuous (trace p z a) := continuous_iff_continuousAt.mpr (fun t => (trace_deriv hz a t).continuousAt)
  unfold clock perturb word det Field.eval Poly.eval
  fun_prop

def orbit (u : ChamberLoopGeometry.Data Γ c) (X : Column) :=
  ∫ t in u.d.a..u.d.c, clock p u.L.z u.d.a X t
def loop (c : ChamberRight.Homoclinic p) (X : Column) :=
  ∫ t, clock p c.z 0 X t
theorem periodic_of_pos (hp : -1 < p.q) (v : ChamberLoopGeometry.Data Γ c)
    (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1)
    (B : Bundle p w (p.A-v.d.low) (p.A+v.d.high) b) :
    ∃ K > (0:ℝ), ∀ e, K*orbit v e=load p.q w (word e) := by
  unfold orbit
  obtain ⟨k,hk,hi,ho⟩ := closed v hr hn B
  refine ⟨k,hk,fun e => ?_⟩
  obtain ⟨_,_,hh⟩ := sum B hp e v.L.ode hk hi ho
  have hf := clock_cont v.L.ode v.d.a e
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ v.d.b)
    (hf.intervalIntegrable _ _),intervalIntegral.integral_of_le v.d.ab.le,
    intervalIntegral.integral_of_le v.d.bc.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact hh

theorem unbounded_solo_of_pos (hp : -1 < p.q) (hs : p.saddleRange)
    (B : Bundle p w (p.A-c.M) (p.A+c.h) b) :
    ∃ K > (0:ℝ), ∀ e, Integrable (clock p c.z 0 e) ∧ K*loop c e=load p.q w (word e) := by
  unfold loop
  obtain ⟨k,hk,hi,ho⟩ := homoclinic_solo hs B
  refine ⟨k,hk,fun e => ?_⟩
  obtain ⟨hr,hf,hh⟩ := sum B hp e c.ode hk hi ho
  have he : IntegrableOn (clock p c.z 0 e) (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hr
  have h : Integrable (clock p c.z 0 e) := by
    rw [←integrableOn_univ,←Iio_union_Ici (a := (0:ℝ))]
    exact integrableOn_union.mpr ⟨hf,he⟩
  refine ⟨h,?_⟩
  rw [←integral_add_compl (s := Ici 0) measurableSet_Ici h,compl_Ici,integral_Ici_eq_integral_Ioi]
  exact hh

end BeaconForce