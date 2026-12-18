import StrandStep261

/-! The lifted wall motion opens all opposite
    collisions and lowers every active loop gap. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
variable (k:Peak v a) (hq:Quint v) {H:Signed (decode v).field (a v)} (s:Solve H)
variable {X y:ℝ} (h:Proper v)
namespace Solve
include k hq h
theorem swing (hX:0≤X) (hy:y<0) (he:(decode v).R y=0):
    ∀ᶠ z:(Key×ℝ)×ℝ in 𝓝 ((locus v,0),y),0<z.1.2 → (decode (s.map z.1.1)).R z.2 < (decode (s.go X z.1)).R z.2:=by
  have hp:Wire.Wall (decode v) (-y):=⟨neg_pos.mpr hy,by rwa [neg_neg]⟩
  obtain ⟨u,hu,hd⟩:=ChamberWeakPath.opens h.1 hX h.2.1 (-y) hp.1 hp.2 (hp.at_min h.well)
    (fun _=>y) (by fun_prop) (neg_neg _).symm
  have hs:=s.moves k hq X h.1
  have hg:(fun t=>(decode (s.go X (locus v,t))).R y) =ᶠ[𝓝 0] (fun t=>(ChamberWeakPath.curve (decode v) X t).R y):=by
    filter_upwards [hs] with t ht
    rw [ht,Route.walk_eq]
  have hv:0<deriv (fun t=>(decode (s.go X (locus v,t))).R y) 0:=hu.trans_eq (hd.congr_of_eventuallyEq hg).deriv.symm
  let W(z:(Key×ℝ)×ℝ):=(z.1.1,z.2)
  let G(z:(Key×ℝ)×ℝ):=(decode (s.go X (W z))).R z.1.2
  have hm:ContDiffAt ℝ 1 W ((locus v,y),0):=by unfold W;fun_prop
  have hl:ContDiffAt ℝ 1 (fun z=>(s.go X (W z),z.1.2)) ((locus v,y),0):=
    ((s.smooth k X).comp (f:=W) ((locus v,y),0) hm).prodMk (by fun_prop)
  have ha:ContDiffAt ℝ 1 (fun z:Site×ℝ=>(decode z.1).R z.2) (s.go X (locus v,0),y):=by
    rw [s.at_zero k hq];have hn:=hy.ne;have hq:=k.q
    unfold Params.R Params.xNull decode;fun_prop (disch:=positivity)
  have hb:ContDiffAt ℝ 1 G ((locus v,y),0):=ha.comp (f:=fun z=>(s.go X (W z),z.1.2)) ((locus v,y),0) hl
  have hc:ContinuousAt (fun z:(Key×ℝ)×ℝ=>((z.1.1,z.2),z.1.2)) ((locus v,0),y):=by fun_prop
  filter_upwards [hc.eventually (growth hb hv)] with z ht hp
  have hh:=ht hp
  change (decode (s.go X (z.1.1,0))).R z.2 < (decode (s.go X z.1)).R z.2 at hh
  rwa [s.begin] at hh

theorem dry (hX:0≤X):∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),Glean (s.map z.1) → 0<z.2 → Dry (s.go X z):=by
  let go:=s.go X
  have hw:=k.well.mode
  have ht:=s.tends k hq X
  have hf:= (works k.q).tendsto.comp ht
  obtain ⟨r,_,hr⟩:=Zeros.uniform_bound (leading_of_good_infinity (infinite_good hw))
  have hg : ∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),∀ m∈Metric.closedBall (0:Plane) r,
      Glean (s.map z.1) → 0<z.2 → m.2<0 → vel (F (go z)) m=0 → False:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro m _
    have hc : Continuous (fun z:Coeff×Plane=>vel z.1 z.2):=by unfold vel hom;fun_prop
    by_cases he : vel (F v) m=0
    swap
    · have hm : Tendsto (fun z:(Key×ℝ)×Plane=>(F (go z.1),z.2)) (𝓝 ((locus v,0),m)) (𝓝 (F v,m)):=
        (hf.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
      filter_upwards [hm.eventually (hc.continuousAt.eventually_ne he)] with z hz _ _ _ hh
      exact hz hh
    rcases lt_or_gt_of_ne (height hw _ he) with hy|hy
    swap
    · filter_upwards [continuousAt_snd.snd.eventually_const_lt hy] with z hz _ _ hh
      exact (hz.not_gt hh).elim
    have hp : ContinuousAt (fun z:(Key×ℝ)×Plane=>(z.1,z.2.2)) ((locus v,0),m):=by fun_prop
    have hr:=(null hw he).2
    filter_upwards [hp.eventually (s.swing k hq h hX hy hr),continuousAt_fst.eventually (ht.eventually (range_near hw))]
      with z hz hh ha hb hy he
    exact ((ha _ hy).trans_lt (hz hb)).ne' (null hh he).2
  change ∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),Glean (s.map z.1) → 0<z.2 → Dry (go z)
  filter_upwards [hg,hf.eventually hr] with z hg hr ha hb y hy he
  let p:=decode (go z)
  have hh : vel (F (go z)) (p.xNull y,y)=0:=by
    change vel (Bautin.model p) _=0
    change p.R y=0 at he
    rw [←Ascend.evalu,p.field_nullcline hy.ne,he];rfl
  exact hg _ (hr hh) ha hb hy hh


theorem lower {c:Knot v} (p:Wire.Panel v c) (hd:deriv (p.gap ∘ Route.walk h.1 X) 0<0):
    ∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),0<z.2 → p.gap (s.go X z)<p.gap (s.map z.1):=by
  have hp:ContDiffAt ℝ 1 p.gap (s.go X (locus v,0)):=by rw [s.at_zero k hq];exact p.analytic.contDiffAt
  have hf:ContDiffAt ℝ 1 (fun w=> -p.gap (s.go X w)) (locus v,0):=(hp.comp _ (s.smooth k X)).neg
  have he:(fun t=>p.gap (s.go X (locus v,t))) =ᶠ[𝓝 0] p.gap ∘ Route.walk h.1 X:=
    (s.moves k hq X h.1).mono fun _ h=>congrArg p.gap h
  have hi:0<deriv (fun t=> -p.gap (s.go X (locus v,t))) 0:=by
    rw [←he.deriv_eq] at hd
    simpa using neg_pos.mpr hd
  filter_upwards [growth hf hi] with z hg ht
  exact neg_lt_neg_iff.mp (by simpa only [s.begin] using hg ht)
end Solve
end Patch
end Chambers.Sct.Jump.Fade
