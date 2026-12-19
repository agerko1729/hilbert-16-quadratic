import AscendDuneLeeCap261
import AscendDuneBay261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

namespace Inlet
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Lee Flight)
variable {p : Params} {m : Plane} {G : Orbit} {s x y : ℝ} {z : ℝ → Space}
theorem visits (hz : Trajectory (model p) z) (hw : ∀ t, 0<(z t).2)
    (hh : ∀ᶠ t in atTop, 0<(affine (z (-t))).2) (hs : s≠0)
    {v w : Space} (hv : v∈Limit.omega (fun t=>z (-t))) (hv' : 0<v.2)
    (hu : w∈Limit.omega (fun t=>z (-t))) (hu' : 0<w.2) (hl : s*(affine v).2<s*(affine w).2) (T : ℝ) :
    ∃ t, t<T ∧ 0<(affine (z t)).2 ∧ 0<s*p.R (affine (z t)).2 := by
  let G := fun a : Space => s*(affine a).2
  have hc (x : Space) (h : 0<x.2) : ContinuousAt G x :=
    continuousAt_const.mul (Wheel.chart_cont h).snd
  have hf : Continuous (G ∘ z) := continuous_iff_continuousAt.mpr
    (fun t => (hc _ (hw t)).comp hz.cont.continuousAt)
  have hf : Continuous (fun t=>G (z (-t))) := hf.comp continuous_neg
  obtain ⟨D,hD⟩ := eventually_atTop.mp hh
  obtain ⟨x,hl,hr⟩ := exists_between hl
  obtain ⟨a,ha,ha'⟩ := Limit.visit hu ((hc _ hu').eventually_mem (Ioi_mem_nhds hr)) (max (-T) D)
  obtain ⟨b,hb,hb'⟩ := Limit.visit hv ((hc _ hv').eventually_mem (Iio_mem_nhds hl)) a
  obtain ⟨c,hc,hc'⟩ := Limit.visit hu ((hc _ hu').eventually_mem (Ioi_mem_nhds hr)) b
  obtain ⟨d,hd,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc a c).Nonempty from ⟨b,hb.le,hc.le⟩) hf.continuousOn
  have he : G (z (-d))<x := (hmin ⟨hb.le,hc.le⟩).trans_lt hb'
  have hu : a<d := hd.1.lt_of_ne (fun h => (h ▸ ha').not_gt he)
  have hv : d<c := hd.2.lt_of_ne (fun h => (h.symm ▸ hc').not_gt he)
  have hy := hD d ((le_max_right _ _).trans (ha.trans hu).le)
  have hm:IsLocalMin (fun t=>G (z t)) (-d):=by
    filter_upwards [Ioo_mem_nhds (neg_lt_neg hv) (neg_lt_neg hu)] with t ht
    have hh:=hmin (show -t∈Icc a c by constructor <;> linarith only [ht.1,ht.2])
    simpa only [mem_setOf_eq,neg_neg] using hh
  exact ⟨-d,by linarith only [(le_max_left (-T) D).trans_lt (ha.trans hu)],hy,
    Spring.local_force hz hw (hz.affine_moving (hw _).ne') hy hs hm⟩

theorem exterior (h : Bay p m) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) (hm : launch m x∈G) (hx : 0<x)
    (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (h₀ : affine (z 0)=launch m y) (hy : x<y) : ∀v∈Limit.omega (fun t=>z (-t)),0<v.2→affine v≠m := by
  obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
  let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
  let B := Perko.Chart.frame
  obtain ⟨r⟩ := NestAnnulus.radius L (horiz p) h.zero hs
  have he := NestAnnulus.unique_hit L (horiz p) h.zero hs r.pos hx r.hit hm
  have hout : affine (z 0)∉B.chords L := by
    rw [h₀,r.interval y (hx.trans hy).le,he]
    exact hy.not_ge
  have hin : m∈B.chords L \ range L.z := by
    refine ⟨?_,?_⟩
    · simpa only [show launch m 0=m by simp [launch]] using (r.interval 0 le_rfl).mpr r.pos.le
    rintro ⟨t,ht⟩
    exact L.regular t (ht.symm ▸ h.zero)
  have ho := B.open_disk (horiz p) L
  have hpos := hz.height_pos hw
  intro w hw' hh he'
  have hW := (Wheel.chart_cont hh).eventually_mem (ho.mem_nhds (he'.symm ▸ hin))
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_closure_iff_nhds.mp (alpha_past hw') _ hW
  exact hout ((clock_chords hz hpos (horiz p) L t 0).mp ha.1)

end Inlet
end Chambers.Ascend.Dune
