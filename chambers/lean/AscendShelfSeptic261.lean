import AscendShelfPrepare261

/-! Any accessible septic focus belongs to the
cleared list unless it is the exceptional opposite
connection. At fixed gap that exception is unique. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles Confinement
open Bautin (model)
variable {x : U} {v : Site} {p r : Params}

theorem Approach.simple (h : Approach x v) (ho : ¬circuit (model h.chart))
    (hf : 0≤Hopf.first (model h.chart) h.src) : Hopf.SimpleMark (model h.chart) h.src := by
  have hs := h.pure
  have hh := h.focused
  obtain ⟨_,hB⟩ := h.box
  refine ⟨h.origin_zero,h.origin_det,h.origin_trace,
    fun x hx => (hs x hx).ne',h.range.infinity,ho,?_,?_⟩
  · apply Capture.nonneutral_of_hyperbolic
    simp only [model_field]
    intro G hg
    have hz : ∃ z, h.chart.field.eval z=0 ∧ Surrounds G z := by
      obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hg
      exact (show Loop h.chart.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
    obtain ⟨z,hz,hu⟩ := hz
    rcases hB.split_zero h.range h.strength.2.1 hh.zero le_rfl hz with hv|rfl
    · exact hB.back hg hz hv hu
    obtain ⟨s⟩ := Retention.section_exists hg
    exact ⟨_,_,s.return_at hg,(hh.strict hf (upper_orbit hg hu hz h.range.pos) (s.return_at hg)).ne⟩
  intro q hq _ ht
  rw [←evalu] at hq
  rw [←trace] at ht
  rcases hB.split_zero h.range h.strength.2.1 hh.zero le_rfl hq with hv|rfl
  · exact ((hB.lower_zero h.range hq hv).2.2.ne ht).elim
  rfl


theorem Approach.attach (h : Approach x v) (ho : ¬circuit (model h.chart))
    (he : grade h.chart=0) (h₅ : Focused.strength h.chart=5) :
    ConnectedComponents.mk x∈Bautin.attached := by
  open Chambers.Affine in
  have h₁ := (grade_zero h.focused).mp he
  have hs := h.simple ho h₁.ge
  obtain ⟨h₂,h₃⟩ := h.focused.third h₁ h₅
  apply Bautin.attached_of_reach (mirror_cleared _ _ hs (ascending _ _ h.range.pos) h₁ h₂ h₃)
  apply mem_closure_of_tendsto ((reverseY_cont.tendsto _).comp h.lands)
  apply Eventually.of_forall
  intro n
  obtain ⟨hm,hg⟩ := h.members n
  exact ⟨mirror_fired _ _ ((h.nests n).larger_fired hm.1 hm.2.2.1) (ascending _ _ (h.nests n).low.pos),hg⟩

def Fault (p : Params) := LargerSide p ∧ Focused p ∧ grade p=0 ∧ Focused.strength p=5 ∧ obstacle p

theorem Approach.fault (h : Approach x v) (hn : ConnectedComponents.mk x∉Bautin.attached)
    (he : grade h.chart=0) (h₅ : Focused.strength h.chart=5) : Fault h.chart := by
  refine ⟨h.range,h.focused,he,h₅,?_⟩
  have hc := not_not.mp (fun hh => hn (h.attach hh he h₅))
  obtain ⟨c,hc',hh⟩ := h.focused.restore ((grade_zero h.focused).mp he) h₅
  have hm := gap_form hc'
  rw [hh] at hm
  exact ⟨c,hc',hm.symm,hc'.mirror (by rw [hh];exact h.pure) (by rwa [hh])⟩

theorem shell_eq (h : LargerSide p) (hg : angularGap p=angularGap r) :
    p.C=shellC r p.q := by
  have := h.left
  have := sub_pos.mpr h.right
  unfold shellC
  rw [←hg]
  unfold angularGap
  field_simp;ring

theorem Fault.same (h : Fault p) (k : Fault r) (hg : angularGap p=angularGap r) : p=r := by
  have hq := obstacle_unique h.2.2.2.2 k.2.2.2.2 hg
  have hC : p.C=r.C := by rw [shell_eq h.1 hg,hq,shell_eq k.1 rfl]
  have hA : p.A=r.A := by
    have he := h.2.2.2.1.trans k.2.2.2.1.symm
    unfold Focused.strength at he
    rw [hq] at he
    exact add_left_cancel (mul_left_cancel₀ (by linarith [k.1.left]) he)
  have he : p.e=r.e := by
    have ht := k.2.1.low ((grade_zero k.2.1).mp k.2.2.1)
    rw [Focused.u,div_lt_iff₀ (add_pos zero_lt_one k.1.pos)] at ht
    have hd : 0<r.q*r.A-r.k := by unfold Params.k;linarith only [ht]
    have ht := h.2.2.1.trans k.2.2.1.symm
    simp only [grade,power,red,Params.θ,Params.k,Params.t,hC,hA,hq] at ht
    exact mul_left_cancel₀ hd.ne' (by unfold Params.k;linarith only [ht])
  have hj : p.j=r.j := by
    rw [←h.2.1.ceiling_eq,←k.2.1.ceiling_eq]
    simp only [ceiling,Params.t,hA,hC,he,hq]
  cases p;cases r;congr

end Chambers.Ascend.Shelf