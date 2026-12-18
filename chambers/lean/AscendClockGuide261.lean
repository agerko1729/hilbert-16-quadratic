import AscendClockPivot261

/-! Move out of the cubic in a strict opposite comparison
cone. The middle return is held fixed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Variation (κ b₀)
open Bautin.Sky (Flight)
open Joint (pivot)
open Motion (col Q)
variable {p : Params} {E x : ℝ} {h : WideLast p E} {a : Base → Plane}
variable (hp : LargerSide p) (hd : h.Dual) (u : Flight h.chart.flipped)
  (ht : 0<h.chart.field.trace h.src) (hr : Cross h.chart h.src x)
  (ha : a h.u=h.src) (hs : AnalyticAt ℝ a h.u)
  (hn : col (h.D a) rad (x,h.u)=0) (h₂ : Q (h.D a) (x,h.u) rad rad=0)

include ht hr in
theorem negκ : κ h.chart<0 := by
  change -h.chart.R h.chart.A/h.chart.A<0
  have hz := (wide_alpha h.range).mp (h.alpha ht hr)
  rw [height_eq (p:=h.chart) h.range.hp]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) h.range.pos

include hp hd u ht hr ha hs hn h₂ in
theorem choose_pivot : ∃ s, h.chart.q^2/h.chart.A<s ∧
    0<col (h.D a) (pivot h.chart s) (x,h.u) ∧
    0<Joint.diffAt h.chart (h.D a) (pivot h.chart s) x := by
  let r := h.chart
  have hD : AnalyticAt ℝ (gapD r a) (Joint.loc r x) := (physical ha hs hr.ray).1
  have hz : a (base r)=h.src := ha
  have hS : FourCycles.Restoration.slice (gapD r a ∘ Joint.chart r) 0=
      FourCycles.Confinement.delta r.field h.src := by
    funext t
    change gapD r a (Joint.chart r (t,0))=_
    rw [Joint.chart_zero,Joint.loc,gapD,original,hz]
  have hs' : (fun t => h.D a (t,h.u))=FourCycles.Confinement.delta r.field h.src := by
    rw [d_eq,ha]
    rfl
  have he : deriv (FourCycles.Confinement.delta r.field h.src) x=0 := by
    rw [←hs',radial (physical ha hs hr.ray).1.differentiableAt,hn]
  have he' : iteratedDeriv 2 (FourCycles.Confinement.delta r.field h.src) x=0 := by
    rw [←hs',radial_two (physical ha hs hr.ray).1,h₂]
  have hα := h.alpha ht hr
  have hi : ChamberClock.admissible r := ⟨h.range.pos,⟨h.range.left,h.range.right⟩,hα.ne⟩
  have hA : r.direction.A≠0 := (Y_wide_first h.box).ne'
  have hoff : (a (base r)).2≠r.A := by
    rw [hz]
    intro hy
    have hu : 0<r.h h.src.2 := (Params.mark_trace (p:=r) h.range.hp h.upper h.zero).symm.trans_gt ht
    rw [hy,Params.h,sub_self,zero_mul,zero_div] at hu
    exact hu.false
  have hv : gapD r a (Joint.loc r x)=0 := by
    rw [Joint.loc,gapD,original,hz]
    exact sub_eq_zero.mpr hr.fix
  obtain ⟨g⟩ := Joint.raw (p:=r) hs (by rw [hz];exact h.upper) (by rw [hz];exact h.zero)
    (by rw [hz];exact hr.ray) hv
  obtain ⟨b⟩ := g.bundle hi hA hoff
  have hk := negκ ht hr
  have hb := h.calibrated hp hd u ht hr he.ge
  obtain ⟨G,P,y,hg,_,hy,hv⟩ := middle hr he.ge
  have hc := ChamberSourceVariation.physical_cap (p:=r)
    ⟨h.range.pos,⟨h.range.left,h.range.right⟩,hα⟩ (.inr ⟨h.range.theta,h.box.beta.le⟩) hg hy hv
  obtain ⟨M,hM,hm,hQ⟩ := b.moments hD (hS.symm ▸ he) (hS.symm ▸ he') hi hc hb hk
  change col (h.D a) (pivot r M) (x,h.u)=0 at hm
  have hI : 0<Joint.diffAt r (h.D a) (pivot r M) x := by
    unfold Joint.diffAt
    change 0<_*_-col (h.D a) (pivot r M) (x,h.u)*_
    rw [hm,zero_mul,sub_zero]
    exact mul_pos hQ (push ha hs hr hn)
  have hd : Continuous (fun s => Joint.diffAt r (h.D a) (pivot r s) x) := by
    unfold Joint.diffAt pivot col Q;fun_prop
  obtain ⟨s,hs',hv⟩ := (eventually_mem_nhdsWithin.and
    ((hd.continuousAt.eventually_mem (Ioi_mem_nhds hI)).filter_mono
    (show 𝓝[>] M≤𝓝 M from nhdsWithin_le_nhds))).exists
  have he : 0<(-(κ r)*(s-M))*col (h.D a) shear (x,h.u) :=
    mul_pos (mul_pos (neg_pos.mpr hk) (sub_pos.mpr hs')) (pushE ha hs hr hn)
  refine ⟨s,hM.trans hs',?_,hv⟩
  change 0<col (h.D a) (pivot r s) (x,h.u)
  simp only [pivot,col,map_sub,map_smul,smul_eq_mul] at hm he ⊢
  linarith only [hm,he]

end Chambers.Ascend.WideLast