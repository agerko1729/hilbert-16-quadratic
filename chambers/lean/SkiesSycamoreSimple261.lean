import SkiesSycamoreSigns261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

namespace Banked
theorem from_signs (hz:p.field.eval m=0) (hp:0<m.2) (ht:p.field.trace m<0)
    (hi:I<J) (hh:∀y∈Icc I J,HasRay p.field m y) (hu:0<δ p.field m I) (hd:δ p.field m J<0):
    Banked p m I J:=by
  have hI:0<I:=(hh I ⟨le_rfl,hi.le⟩).pos
  obtain ⟨u,hv,he,_⟩:=find_cross false (f:=δ p.field m) hi
    (fun t hx=>((hh t hx).regular hz).1.sub analyticAt_id) ⟨hu.le,hd.le⟩
  have hx:Cross p m u:=⟨hz,hp,hh _ hv,sub_eq_zero.mp he⟩
  refine ⟨⟨hI.trans hi,?_,hd⟩,hI,hi,hu,ht⟩
  intro y hy
  rcases le_total y I with hg|hg
  · exact disk_return hx.periodic hx.surrounds hz (horiz p) hx.ray.pos hx.launch_mem _ ⟨hy.1,hg.trans hv.1⟩
  exact hh _ ⟨hg,hy.2⟩
theorem keeps (w:Banked p m I J) (hz:p.field.eval m=0) (hp:0<m.2)
    {a : Base → Plane} (ha : a (base p)=m) (hs : AnalyticAt ℝ a (base p))
    (he : ∀ᶠ v in 𝓝 (base p),(fit p v).field.eval (a v)=0) :
    ∀ᶠ v in 𝓝 (base p),Banked (fit p v) (a v) I J:=by
  have hh:∀s∈Icc I J,HasRay (fit p (base p)).field (a (base p)) s:=by
    rw [original,ha];exact fun s h=>w.core.2.1 s ⟨w.left.trans_le h.1,h.2⟩
  have h₀ : (fit p (base p)).field.eval (a (base p))=0 := by rw [original,ha];exact hz
  have hv (x : ℝ) (hx : x∈Icc I J) :
      Tendsto (fun v => δ (fit p v).field (a v) x) (𝓝 (base p)) (𝓝 (δ p.field m x)) := by
    have hc := (fixed_ray hs (hh x hx) h₀).tendsto
    rw [original,ha] at hc
    exact hc
  have hg : ContinuousAt (fun v => (fit p v).field.trace (a v)) (base p) := by
    have ht := hs.continuousAt
    simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
    fun_prop
  have hs' : (fit p (base p)).field.trace (a (base p))<0 := by rw [original,ha];exact w.sink
  filter_upwards [he,hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ hp)),
    hg.eventually_mem (Iio_mem_nhds hs'),fixed_band hs hh h₀,
    (hv _ ⟨le_rfl,w.ij.le⟩).eventually (Ioi_mem_nhds w.up),
    (hv _ ⟨w.ij.le,le_rfl⟩).eventually (Iio_mem_nhds w.core.2.2)] with v he hp ht hr h₁ h₂
  exact from_signs he hp ht w.ij hr h₁ h₂
variable (w:Banked p m I J) (hp:Area p)
include w hp
theorem simple (h:Cross p m x):deriv (δ p.field m) x≠0:=by
  intro hn
  obtain ⟨a,ha,hs,he,_⟩ := branch (p:=p) (v:=base p) hp.range.2.2.2 h.pos h.zero
    (good_det (enclosed_good h.surrounds h.zero))
  let D := gapD p a
  let t := (x,base p)
  obtain ⟨hd,hr,hb,hq⟩ := action (hp.mode h w.sink hn.le) ha hs h w.sink hn
  obtain ⟨hf,hg⟩ := changes hd hr hb hq
  have h₀ : D t=0 := by simp only [D,t,gapD,original,ha];exact sub_eq_zero.mpr h.fix
  have hv:HasRay (fit p (base p)).field (a (base p)) x:=by rw [original,ha];exact h.ray
  have hz:(fit p (base p)).field.eval (a (base p))=0:=by rw [original,ha];exact h.zero
  have ht : ∀ᶠ z in 𝓝 t,D z=D t →
      ((z.1<I ∨ J<z.1) ∧ 0≤Motion.col D rad z) ∨ (z.1∈Ioo I J ∧ Motion.col D rad z≤0) := by
    filter_upwards [continuousAt_snd.eventually (w.keeps h.zero h.pos ha hs he),hd.eventually_analyticAt,
      continuousAt_snd.eventually he,continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ h.pos))),
      (regular_ray (fit_reg p).contDiffAt.analyticAt hs hv hz).2] with z hw hd hz hP hR he
    have hx' : Cross (fit p z.2) (a z.2) z.1 := ⟨hz,hP,hR,sub_eq_zero.mp (he.trans h₀)⟩
    have hc : deriv (δ (fit p z.2).field (a z.2)) z.1=Motion.col D rad z := Ascend.radial hd.differentiableAt
    rw [←hc];exact hw.locate hx'
  rcases w.locate h with ⟨hl,_⟩|⟨hl,_⟩
  · have hh : ∀ᶠ z in 𝓝 t,z.1<I ∨ J<z.1 := by
      rcases hl with hl|hl
      · exact (continuousAt_fst.eventually_mem (Iio_mem_nhds hl)).mono fun _ h => .inl h
      exact (continuousAt_fst.eventually_mem (Ioi_mem_nhds hl)).mono fun _ h => .inr h
    obtain ⟨z,⟨h₁,h₂⟩,he,hs⟩ := (hf.and_eventually (ht.and hh)).exists
    rcases he h₁ with h|h
    · exact h₂.not_ge h.2
    exact hs.elim (fun hh => hh.not_ge h.1.1.le) (fun hh => hh.not_ge h.1.2.le)
  have hh : ∀ᶠ z in 𝓝 t,z.1∈Ioo I J := continuousAt_fst.eventually_mem (Ioo_mem_nhds hl.1 hl.2)
  obtain ⟨z,⟨h₁,h₂⟩,he,hs⟩ := (hg.and_eventually (ht.and hh)).exists
  rcases he h₁ with h|h
  · exact h.1.elim (fun hh => hh.not_ge hs.1.le) (fun hh => hh.not_ge hs.2.le)
  exact h₂.not_ge h.2


end Banked
end Chambers.Skies.Median.Haven.Sycamore