import AscendDuneUniform261
import AscendDuneRestore261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

theorem follows {g : ℝ→Coeff × Plane} {t s : ℝ} (hg : Continuous g) (hs : s≤t)
    (h : ∀y∈Icc s t,g y∈PathBase) : JoinedIn PathBase (g s) (g t) := by
  have hp := ((convex_Icc s t).isPathConnected ⟨s,le_rfl,hs⟩).image hg
  exact (hp.joinedIn _ (mem_image_of_mem g ⟨le_rfl,hs⟩) _ (mem_image_of_mem g ⟨hs,le_rfl⟩)).mono
    (by rintro _ ⟨z,hz,rfl⟩;exact h _ hz)
namespace Shore
variable (w : Shore) {v t y : ℝ} {z : Plane}

def pivot (z : Plane) := ((w.site z.1 z.2).emit,w.mark z.1)
theorem pivot_cont : Continuous w.pivot := w.siteC.prodMk (w.markC.comp continuous_fst)
theorem state (h : w.Safe v t) : w.pivot (v,t)∈PathBase := ⟨(w.sound h).live,w.center _ _⟩
theorem beach (h : w.Safe v t) : ∃ b,w.Safe b 0 ∧ JoinedIn PathBase (w.pivot (v,t)) (w.pivot (b,0)) := by
  obtain ⟨b,hb,hl⟩ := w.stripe h
  have he : JoinedIn PathBase (w.pivot (v,t)) (w.pivot (b,t)) :=
    follows (g:=fun s=>w.pivot (s,t)) (w.pivot_cont.comp (continuous_id.prodMk continuous_const))
      hb fun _ hs=>w.state (w.stretch h hs.1)
  have hv : JoinedIn PathBase (w.pivot (b,0)) (w.pivot (b,t)) :=
    follows (g:=fun s=>w.pivot (b,s)) (w.pivot_cont.comp (continuous_const.prodMk continuous_id))
      h.2.1 fun _ hs=>w.state (hl _ hs)
  exact ⟨b,hl 0 ⟨le_rfl,h.2.1⟩,he.trans hv.symm⟩
end Shore

variable {u : Site}
theorem Ready.across (h : Ready n u m) (ha : 0<u.a) (hb : u.b<0) (hn : n≠0) :
    ∃v z,Ready n v z ∧ JoinedIn U u.emit v.emit ∧ 0<v.a ∧ 0<v.b := by
  obtain ⟨w,v,t,he,hh,hv⟩ := h.restore ha hb
  obtain ⟨b,hb,hj⟩ := w.beach hv
  let V:=w.site b 0
  let z:=w.mark b
  have hl := w.sound hb
  have hA : 0<V.a := hl.first
  have hB : V.b=0 := by simp [V,Shore.site,Site.b]
  have hz : vel V.emit z=0 := w.center b 0
  obtain ⟨hU,hc⟩ := carry hj
  change JoinedIn U (w.site v t).emit V.emit at hU
  change sizes (w.site v t).emit (w.mark v)=sizes V.emit z at hc
  rw [he] at hU
  rw [he,hh,h.low.1.size] at hc
  have ho : occupied V.emit z := occupied_iff.mpr (by rw [←hc]; change (n:ℕ∞)≠0; exact_mod_cast hn)
  have hu : Ready n V z := by
    refine ⟨hl.toCanvas,hl.pure,⟨hz,(hl.marks z hz).1,hl.live,hc.symm⟩,CW.of_focus (occupied_focus ho).2 ?_⟩
    rw [Site.jacobian]
    exact mul_pos (zero_lt_one.trans hl.hor) (mul_pos w.size ((zero_lt_one.trans w.trace).trans hb.1))
  have hf : ContinuousAt (fun s : ℝ=>(V.a,s)) 0 := by fun_prop
  have hv : (V.a,(0:ℝ))=V.2.2 := Prod.ext rfl hB.symm
  obtain ⟨s,⟨ht,hh⟩,hs⟩ := (((hf.eventually (hv.symm ▸ hu.near hn)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨_,_,ht,hU.trans hh,hA,hs⟩

/-- All occupied source classes reach the quadrant with both strictly
positive affine velocities on the saddle axes. -/
theorem interior (h : x∈Last.sector n 2 0) (hn : n≠0) :
    ∃u m,Ready n u m ∧ JoinedIn U x.val u.emit ∧ 0<u.a ∧ 0<u.b := by
  obtain ⟨u,m,hu,hj,ha,hb⟩ := generic h hn
  obtain ⟨z,hh,_⟩ := passive h hu hj ha hb
  have ha := hu.side hh hn ha
  rcases hb.lt_or_gt with hb|hb
  · obtain ⟨v,k,hv,hl,hh⟩ := hu.across ha hb hn
    exact ⟨_,_,hv,hj.trans hl,hh⟩
  exact ⟨_,_,hu,hj,ha,hb⟩
end Chambers.Ascend.Dune
