import AscendUpperPoint261
import AscendUpperRoof261
import AscendFenceFlat261
import AscendFenceFirst261

/-! Tightness of the three section radii needs exclusion of
mixed circuits only on the first side. On a dual greatest
ordinate either that side carries a flight, the limiting middle
root is cubic, or the trace and first focal quantity vanish. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement One.Stable
open Bautin (model)
open Bautin.Sky (Flight roofHalf)
variable {p : Params} {b : Positive.Profile} {m : Plane} {r E : ℝ}

theorem roof_limit_ray {ι : Type*} {l : Ultrafilter ι}
    {q : ι → Params} {a : ι → Plane} {v : ι → ℝ}
    (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p))) (hm : Tendsto a l (𝓝 m))
    (h : FullBox p b) (w : LargerSide p) (hh : Short p)
    (he : p.field.eval m=0) (hy : p.A≤m.2) (hn : ¬Nonempty (Flight p)) (hr : ∀ i, Cross (q i) (a i) (v i)) :
    ∃ r, Tendsto v l (𝓝 r) ∧ ((r=0 ∧ p.field.trace m=0) ∨ Cross p m r) := by
  have hu := h.pure w hh
  have hs : SimpleZeros (model p) := fun x hx => (hu x hx).ne'
  have hG : ∀ᶠ i in (l:Filter ι), ∃ G, (field (model (q i))).PeriodicOrbit G ∧
      launch (a i) (v i)∈G ∧ Lift.up '' G⊆roofHalf :=
    Eventually.of_forall (fun i => ⟨_,(hr i).periodic,(hr i).launch_mem,
      Bautin.Sky.upper_lift (upper_orbit (hr i).periodic (hr i).surrounds (hr i).zero (hr i).pos)⟩)
  have hh' := fun hg => hn ((w.upper hu).roof_flight hg)
  obtain ⟨x,hx,hk⟩ := Limit.periodic_within Bautin.Sky.closed_roof hf hs w.infinity hh' hG
  let r := x.1-m.1
  have ht : Tendsto v l (𝓝 r) := by simpa [launch,r] using hx.fst_nhds.sub hm.fst_nhds
  have hpos := ge_of_tendsto ht (Eventually.of_forall (fun i => (hr i).ray.pos.le))
  have hy' : x.2=m.2 := tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch m r=x := by ext <;> simp [launch,r,hy']
  refine ⟨r,ht,?_⟩
  rcases hk with ⟨hk,htr⟩|⟨G,hG,hxG⟩
  · have hz := h.unique_zero w hh.soft he hy ((evalu p x).trans hk) (hy'.symm ▸ hy)
    exact .inl ⟨by simp [r,hz],(trace p m).trans (hz ▸ htr)⟩
  rw [model_field] at hG
  have hz := wide_upper_point h w hh he hy hG (ha.symm ▸ hxG)
  have hp : 0<r := by
    rcases hpos.eq_or_lt with e|e
    swap
    · exact e
    rw [←e] at ha
    have ha' : x=m := by simpa [launch,show ((0,0):Plane)=0 from rfl] using ha.symm
    obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,hv⟩ := hxG
    have hk := (show Loop p.field from ⟨z,hd,hu,T,hT,hper⟩).regular t
    exact (hk (by change p.field.eval (z t)=0; rw [hv,ha',he])).elim
  exact .inr ⟨he,w.pos.trans_le hy,disk_return hG hz he (horiz p) hp (ha.symm ▸ hxG) r ⟨hp,le_rfl⟩,
    periodic_fixed hG hz he (horiz p) hp (ha.symm ▸ hxG)⟩

namespace WideLast
variable (h : WideLast p E)
theorem roof_pick (hc : ¬Nonempty (Flight h.chart)) (v : ℕ → ℝ) (hv : ∀ n,Cross (fit p (h.v n)) (h.a n) (v n)) :
    ∃ r, Tendsto v tail (𝓝 r) ∧ h.LimitRoot r :=
  roof_limit_ray ((fit_cont p).continuousAt.tendsto.comp h.near) h.src_lim h.box h.range h.left h.zero h.above hc hv

theorem roof_limits (hc : ¬Nonempty (Flight h.chart)) : Nonempty h.Radii := by
  obtain ⟨x,hx,hx'⟩ := h.roof_pick hc _ (fun n => (h.nests n).low)
  obtain ⟨y,hy,hy'⟩ := h.roof_pick hc _ (fun n => (h.nests n).mid)
  obtain ⟨z,hz,hz'⟩ := h.roof_pick hc _ (fun n => (h.nests n).high)
  exact ⟨⟨x,y,z,le_of_tendsto_of_tendsto hx hy (Eventually.of_forall (fun n => (h.nests n).lc.le)),
    le_of_tendsto_of_tendsto hy hz (Eventually.of_forall (fun n => (h.nests n).cr.le)),
    hx',hy',hz',hx,hy,hz⟩⟩

open Motion
def cubic : Prop := ∃ r, Cross h.chart h.src r ∧
    deriv (Confinement.delta h.chart.field h.src) r=0 ∧
    iteratedDeriv 2 (Confinement.delta h.chart.field h.src) r=0

theorem roof_case (hp : LargerSide p) (hd : h.Dual) :
    Nonempty (Flight h.chart) ∨ (0<h.chart.field.trace h.src ∧ h.cubic) ∨
      (h.chart.field.trace h.src=0 ∧ Hopf.first (model h.chart) h.src=0) := by
  by_cases hc : Nonempty (Flight h.chart)
  · exact .inl hc
  obtain ⟨s⟩ := h.roof_limits hc
  rcases h.tr_nonneg.eq_or_lt with ht|ht
  · exact .inr (.inr ⟨ht.symm,first_flat s hp hd ht.symm⟩)
  have hC : Cross h.chart h.src s.c := s.mid.resolve_left (fun hh => ht.ne' hh.2)
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  obtain ⟨h₁,h₂,_⟩ := flat s hp hd ht ha hs ha' ha''
  have hu := (physical ha hs hC.ray).1
  rw [←radial hu.differentiableAt,d_eq,ha] at h₁
  rw [←radial_two hu,d_eq,ha] at h₂
  exact .inr (.inl ⟨ht,s.c,hC,h₁,h₂⟩)

end WideLast
end Chambers.Ascend
