import AscendRoofRiser261
import AscendRoofFollow261
import AscendRoofMargin261

/-! An opposite mixed circuit cannot stop ascent in a
single-nest chamber while the upper mark is strong. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
open Bautin.Sky (Flight)
variable {p : Params} {E : ℝ} {h : WideLast p E}

theorem escape_back (s : h.Radii) (hp : LargerSide p) (hd : h.Single) (he : E<sunken p)
    (u : Flight h.chart.flipped) (ht : 0<h.chart.field.trace h.src) : False := by
  obtain ⟨a,ha,hs,ha',ha''⟩ := h.graph
  have hx := ht.ne'
  have hc : Cross h.chart h.src s.c := s.mid.resolve_left (fun hh => hx hh.2)
  have hr : Cross h.chart h.src s.r := s.high.resolve_left (fun hh => hx hh.2)
  obtain ⟨L,R,hL,hl,hR,_,hn,hh⟩ := window hr ht hc.ray.pos s.cr
  have ht' : ∀ r∈Icc L R, Confinement.HasRay h.chart.field h.src r :=
    fun _ h => hh _ ⟨hL.trans_le h.1,h.2⟩
  have hn' := s.exterior hp ha hs ha'' (hl.trans_le s.cr) hR hn ht'
  obtain ⟨hm,hmd⟩ := s.mid_slopes hp ha hs ha'' hc
  let P := fun z : Point => h.D a z=0 ∧ 0<col (h.D a) rad z
  have hinit : ∀ᶠ n in (tail:Filter ℕ), P ((h.nests n).c,h.v n) := by
    filter_upwards [hm,ha''] with n hm he
    refine ⟨?_,hm⟩
    change Confinement.delta (fit p (h.v n)).field (a (h.v n)) (h.nests n).c=0
    rw [he]
    exact sub_eq_zero.mpr (h.nests n).mid.fix
  have htr : ∀ᶠ v in 𝓝 h.u, 0<(fit p v).field.trace (a v) := by
    have hu : ContinuousAt (fun v => (fit p v).field.trace (a v)) h.u := by
      have hv := hs.continuousAt
      simp only [fit,Params.field,Field.trace,Poly.dx,Poly.dy]
      fun_prop
    exact hu.eventually_mem (Ioi_mem_nhds (by rw [ha];exact ht))
  have pos : 0<(a h.u).2 := by rw [ha];exact h.upper
  have hg' : ∀ᶠ w in 𝓝 (s.c,h.u), P w → Nonempty (Stack (fit p w.2) (a w.2)) := by
    filter_upwards [continuousAt_snd.eventually htr,continuousAt_snd.eventually ha',
      continuousAt_snd.eventually (hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds pos)),
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hl (s.cr.trans_lt hR)),
      continuousAt_snd.eventually (returns ha hs ht'),continuousAt_snd.eventually hn',
      (physical ha hs hc.ray).1.eventually_analyticAt] with z ht he hy hx hh hn ha hP
    apply gain ht he hy hx.2 (fun t h => hh t ⟨hx.1.le.trans h.1,h.2⟩) hn hP.1
    rw [←d_eq h a,radial ha.differentiableAt]
    exact hP.2
  have han := (physical ha hs hc.ray).1
  have hY : 0<h.chart.direction.A := Y_wide_first h.box
  have hq := (h.calibrated_back hp u ht hc hmd).qpos.le
  have hnd : 0≤col (h.D a) rad (s.c,h.u) := by
    rw [←radial han.differentiableAt,d_eq,ha];exact hmd
  obtain ⟨g⟩ := crest (p:=h.chart) (x:=(s.c,h.u)) rfl han h.range hY (negκ ht hc).le hq hnd
    (fun h₀ => ⟨push ha hs hc h₀,unturned ht hc ha hs h₀⟩)
  have hβ : ∀ᶠ v in 𝓝 h.u, 0<(fit p v).β :=
    (beta_cont p h.u h.range.pos).eventually_mem (Ioi_mem_nhds h.box.beta)
  have hE : ∀ᶠ w in 𝓝 h.u,E<w.2.1 :=
    continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds (h.back_margin hp u he))
  have h₀ : (g.path ((s.c,h.u),0)).2=h.u := congrArg Prod.snd g.origin
  rw [←g.origin] at hg'
  rw [←h₀] at hβ hE
  have hm : ∀ᶠ z in 𝓝 ((s.c,h.u),(0:ℝ)), ContinuousAt g.path z ∧
      (P z.1 → E≤z.1.2.2.1 → 0≤z.2 → E≤(g.path z).2.2.1 ∧ Full p (g.path z).2) := by
    filter_upwards [g.smooth.eventually_analyticAt,g.level,g.keeps,g.smooth.continuousAt.snd.eventually hE,
      g.smooth.continuousAt.eventually hg',g.smooth.continuousAt.snd.eventually hβ] with z hh hl hk hv hg hz
    refine ⟨hh.continuousAt,fun hP hE ht => ⟨hv.le,hz.le,_,hg ?_⟩⟩
    exact ⟨hl.trans hP.1,hk ht hP.2⟩
  obtain ⟨T,hT,hg⟩ := Motion.duration (hm.and g.moves)
  let w (n : ℕ) := ((h.nests n).c,h.v n)
  have ht : Tendsto w tail (𝓝 (s.c,h.u)) := s.cc.prodMk_nhds h.near
  let f (n : ℕ) (t : ℝ) := (g.path (w n,t)).2
  apply h.obstruction hp (u:=f) hT hY
  filter_upwards [ht.eventually hg,ht.eventually g.begins,hinit] with n hg hs hP
  have h₀ : f n 0=h.v n := congrArg Prod.snd hs
  have h₁ (t : ℝ) : (f n t).1=(h.v n).1+t*h.chart.direction.A := g.first _
  have h₂ (t : ℝ) (ht : t∈Icc 0 T) := (hg t ht).1.2 hP (h.members n).2.1 ht.1
  have h₃ (t : ℝ) (ht : t∈Icc 0 T) : LargerSide (fit p (f n t)) := by
    apply larger_fit hp
    rw [h₁]
    exact add_pos_of_pos_of_nonneg (h.mirror n hp).pos (mul_nonneg ht.1 hY.le)
  have hu := outward_safe (p:=p) (f:=f n) (T:=T) (by rw [h₀];exact (h.members n).2.2.1.target_mem) (by rw [h₀];exact hd n)
    (fun t ht => ⟨h₃ t ht,(h₂ t ht).2,(hg t ht).2⟩)
  refine ⟨h₀,?_,fun t ht => ⟨h₁ t,(h₂ t ht).1,?_,(h₂ t ht).2⟩⟩
  · exact fun t ht => ((hg t ht).1.1.snd.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact fun hn => ((regular_iff _).mp (hu t ht)) (.inr (.inr (.inr hn)))

end Chambers.Ascend.WideLast