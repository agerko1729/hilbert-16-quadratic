import DuplexPortExit261

/-! Choose a nearby generic integral curve in the same
surface component. No assumption is made about the invariant
of the original trajectory. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Ascend (score sheet)
open Two (model)
variable {p : Params}

theorem Wall.generic (h : Wall p) (hv : Pulse p) (hn : score p<0) :
    ∃a,Wall a ∧ Ready a ∧ 0≤score a ∧ JoinedIn surface (model p) (model a) := by
  obtain ⟨b,hb⟩ := h.box hv
  have hg := flow_pos h.bay hb.large (hb.radius.trans_eq (roof_eq h.bay))
  let V (u : ℝ) := train p u p.A
  have he : V (gauge p)=p := train_start h hg
  have hc : Continuous (fun u => (p.A,along p u p.A)) := by unfold along;fun_prop
  have hd : Continuous (fun u => model (V u)) :=
    (Ascend.fit_cont p).comp ((Ascend.lift_continuous p).comp hc)
  have ha : Continuous (fun u => score (V u)) := by
    change Continuous (fun u => score (sheet p (p.A,along p u p.A)))
    simp only [sheet_score h.bay h.bay.A]
    unfold along;fun_prop
  have ht := hc.tendsto (gauge p)
  rw [along_start hg] at ht
  have hs := ha.tendsto (gauge p)
  rw [he] at hs
  have hu := (ht.eventually (pulse_open h hv)).and (hs.eventually (Iio_mem_nhds hn))
  obtain ⟨a,z,hg',hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hactive (u : ℝ) (hl : gauge p≤u) (hr : u<z) : p.A∈active p u := by
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hu ⟨hg'.1.trans_le hl,hr⟩
    have hj : JoinedIn surface (model (V (gauge p))) (model (V u)) := by
      apply line hl hd.continuousOn
      intro x hx
      obtain ⟨⟨h₁,h₂⟩,_⟩ := hu ⟨hg'.1.trans_le hx.1,hx.2.trans_lt hr⟩
      exact ⟨h₁,h₁.pulse h₂⟩
    rw [he] at hj
    exact ⟨le_rfl,h₁,h₂,h₃,hj⟩
  by_cases ht : score (train p (gauge p) (roof p))=0
  · obtain ⟨x,hx,hr⟩ := exists_between hg'.2
    exact leaves h hv ⟨_,hactive x hx.le hr⟩ (fun hh => hx.ne (roof_inj h.bay hb.large (ht.trans hh.symm)))
  exact leaves h hv ⟨_,hactive _ le_rfl hg'.2⟩ ht

def lower (p : Params) (s : ℝ) := sheet p (p.A,p.e-s)
theorem lower_cont (p : Params) : Continuous (fun s => model (lower p s)) :=
  (Ascend.fit_cont p).comp ((Ascend.lift_continuous p).comp (by fun_prop))
theorem Wall.lower_zero (h : Wall p) : lower p 0=p := by rw [lower,sub_zero,h.focus.sheet_eq]
theorem Wall.lower_score (h : Wall p) (s : ℝ) :
    score (lower p s)=score p+(p.q*p.A-p.k)*s := by
  have he := sheet_score (e:=p.e) h.bay h.bay.A
  rw [h.focus.sheet_eq] at he
  rw [lower,sheet_score h.bay h.bay.A,he];ring
theorem Wall.lower_root (h : Wall p) (s y : ℝ) :
    (lower p s).R y=p.R y+s*(p.A-y) := by
  unfold lower sheet Ascend.fit Ascend.liftSheet Params.R
  simp only [Params.xNull]
  rw [←h.focus.ceiling_eq]
  unfold Ascend.ceiling
  ring
theorem Wall.lower (h : Wall p) {s : ℝ} (hs : 0≤s) : Wall (Port.lower p s) := by
  apply wall (sheet_bay h.bay h.bay.A) (sheet_root h.bay h.bay.A)
  · intro y hy
    change 0<(Port.lower p s).R y
    rw [h.lower_root]
    exact add_pos_of_pos_of_nonneg (h.down y hy) (mul_nonneg hs (sub_nonneg.mpr (hy.2.le.trans h.bay.A.le)))
  intro y hy
  change 0<(Port.lower p s).R y
  rw [h.lower_root]
  exact add_pos_of_pos_of_nonneg (h.short y hy) (mul_nonneg hs (sub_nonneg.mpr hy.2.le))
theorem Wall.fall (h : Wall p) (hv : Ready p) (hn : 0≤score p) {s : ℝ} (hs : 0≤s) :
    JoinedIn surface (model p) (model (Port.lower p s)) := by
  have ht := sub_pos.mpr (h.index hn)
  have hj := line hs (lower_cont p).continuousOn (fun x hx => by
    have hw := h.lower hx.1
    refine ⟨hw,?_⟩
    rcases hx.1.eq_or_lt with rfl|hh
    · rwa [h.lower_zero]
    apply hw.first
    rw [hw.gt,h.lower_score]
    exact add_pos_of_nonneg_of_pos hn (mul_pos ht hh))
  rwa [h.lower_zero] at hj
end Chambers.Fence.Port