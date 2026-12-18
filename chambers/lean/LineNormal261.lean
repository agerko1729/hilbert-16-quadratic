import LineUnique261
import NoEscape261

/-! Undo the damping and time normalization for the invariant
horizontal line. Hyperbolicity at infinity removes the exceptional
exponents 0 and 1. -/
open Set Function
noncomputable section
namespace Chambers.Line
open Chambers.Affine
open FourCycles (DoubleParams)
variable {f g : Coeff}

def form (q C e j : ℝ) : Coeff := ![j,1,e,q,-1,C,0,0,0,0,1,0]

theorem form_field (q C e j : ℝ) :
    field (form q C e j) = (⟨q,C,0,e,j⟩ : DoubleParams).field := by
  simp [field,form,DoubleParams.field,DoubleParams.chart,FourCycles.Perko.Chart.field]

theorem normalized {q C e j : ℝ} (hf : form q C e j ∈ Chambers.U) :
    (field (form q C e j)).cycles.encard ≤ 1 := by
  let p : DoubleParams := ⟨q,C,0,e,j⟩
  have he : field (form q C e j) = p.field := form_field _ _ _ _
  have ha := regular_of_mem hf (1,0) (by simp)
  have hb := regular_of_mem hf (0,1) (by simp)
  have hc := no_repeated_direction (p:=(1,0)) hf (by simp) (by simp [ang,hom,form])
  have hs : Shape p := ⟨rfl,by simpa [hom,form,p] using ha,
    by simpa [turn,form,p,DoubleParams.k] using hc,by simpa [hom,form,p] using hb⟩
  rw [he]
  apply hs.unique
  intro m hm
  rw [←he] at hm ⊢
  rw [field_trace]
  exact occupied_trace hf hm

def xy (f : Coeff) : Prop := f 6=0 ∧ f 7=0 ∧ f 8=0 ∧ f 9=0 ∧ f 10=1 ∧ f 11=0

def linear (f : Coeff) : Matrix2 := ((1/f 1,0),(0,-f 4/f 1))

def target (f : Coeff) : Coeff := form (f 3) (f 5/(f 4)^2) (-f 2/(f 1*f 4)) (f 0/(f 1)^2)

theorem xy.normal (h : xy f) (hd : f 1 ≠ 0) (hb : f 4 ≠ 0) :
    Pushes (linear f) 0 ((f 1)⁻¹ • f) (target f) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  constructor
  · simp [linear,determinant,wedge,hd,hb]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero,smul_hom]
  ext <;> simp [target,form,linear,act,hom,h₁,h₂,h₃,h₄,h₅,h₆] <;> field_simp

theorem xy.bound (h : xy f) (hf : f ∈ Chambers.U) (hd : f 1 ≠ 0) (hb : f 4 ≠ 0) :
    (field f).cycles.encard ≤ 1 := by
  have hn := h.normal hd hb
  have he := congrArg Prod.fst (sizes_scale (inv_ne_zero hd) f 0)
  change (field f).cycles.encard = (field ((f 1)⁻¹ • f)).cycles.encard at he
  rw [he,hn.conjugacy.cycle_count]
  exact normalized (hn.regular.mpr ((scale_U (inv_ne_zero hd) f).mpr hf))

open Filter
open scoped Topology

theorem generic (x : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), x+t ≠ 0 := by
  rcases eq_or_ne x 0 with rfl|h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (show 0<t from ht).ne'
  have hd : Continuous (fun t : ℝ => x+t) := by fun_prop
  exact (hd.continuousAt.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds

theorem perturb (f z : Coeff) (hf : f ∈ Chambers.U) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f+t • z ∈ Chambers.U ∧ (field (f+t • z)).cycles.encard = (field f).cycles.encard := by
  have hc : Continuous (fun t : ℝ => f+t • z) := by fun_prop
  have hd := hc.tendsto 0
  simp only [zero_smul,add_zero] at hd
  have he : ∀ᶠ g in 𝓝 f, g∈ Chambers.U := open_U.mem_nhds hf
  exact (hd.eventually (he.and ((Capture.upper f hf).stable hf))).filter_mono nhdsWithin_le_nhds

theorem xy.unique (h : xy f) (hf : f ∈ Chambers.U) : (field f).cycles.encard ≤ 1 := by
  let z : Coeff := ![0,1,0,0,1,0,0,0,0,0,0,0]
  obtain ⟨t,⟨hg,he⟩,ha,hb⟩ := ((perturb f z hf).and ((generic (f 1)).and (generic (f 4)))).exists
  have h' : xy (f+t • z) := by simpa [xy,z] using h
  rw [←he]
  exact h'.bound hg (by simpa [z] using ha) (by simpa [z] using hb)

end Chambers.Line
