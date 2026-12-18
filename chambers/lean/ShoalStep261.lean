import ShoalDome261

/-! Lift an arbitrary differentiable path on the second-order
    wall into the return sector. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open Fade (Quint score axis Domain tower is_tower)
open Fade.Patch (growth)
structure Lane (v:Site) (P:ℝ→Space):Prop where
  home:P 0=axis v
  smooth:ContDiffAt ℝ 1 P 0
  fall:¬Wet v → ∀ y:ℝ,y<0 → (decode v).R y=0 → deriv (fun t=>(decode (tower (P t))).R y) 0<0
  leave:¬circuit (F v) ∨ ∃ c:Knot v,∃ p:Board v c,deriv (p.gap ∘ tower ∘ P) 0<0
namespace Patch
variable (k:Peak v a) (hq:Quint v) {H:Signed (decode v).field (a v)} (s:Solve H)
variable {P:ℝ→Space} (X:Lane v P)
def step (_X:Lane v P) (w:Key×ℝ):Key:=(w.1.1+(P w.2-axis v),w.1.2.1,gain w.1+w.2*rod w.1)
@[simp] theorem begin_step (w:Key):step X (w,0)=w:=by simp [step,X.home,gain]
theorem step_reg:ContDiffAt ℝ 1 (step X) (locus v,0):=by
  have h:ContDiffAt ℝ 1 (fun z:Key×ℝ=>P z.2) (locus v,0):=X.smooth.comp (f:=Prod.snd) (locus v,0) contDiffAt_snd
  refine (contDiffAt_fst.fst.add (h.sub contDiffAt_const)).prodMk ?_
  unfold rod gain;fun_prop
theorem step_tends:Tendsto (step X) (𝓝 (locus v,0)) (𝓝 (locus v)):=by
  simpa only [begin_step] using (step_reg X).continuousAt.tendsto
theorem step_zero (t:ℝ):step X (locus v,t)=floor (P t):=by
  simp [step,locus,rod,gain,floor]
theorem step_inside {w:Key} {t:ℝ} (hw:w∈Border) (ht:0<t):step X (w,t)∈Quarter:=
  ⟨hw.1,hw.2.1,add_pos_of_nonneg_of_pos hw.2.2.ge (mul_pos ht hw.1)⟩
namespace Solve
def go:=s.map ∘ step X
@[simp] theorem begin (w:Key):s.go X (w,0)=s.map w:=by simp [go]
include k in
theorem smooth:ContDiffAt ℝ 1 (s.go X) (locus v,0):=by
  have h:ContDiffAt ℝ 1 s.map (step X (locus v,0)):=by rw [begin_step];exact s.map_reg k
  exact h.comp _ (step_reg X)
include k hq
theorem at_zero:s.go X (locus v,0)=v:=by rw [s.begin,s.base_map k hq]
theorem tends:Tendsto (s.go X) (𝓝 (locus v,0)) (𝓝 v):=(s.upto k hq).comp (step_tends X)
theorem moves:(fun t=>s.go X (locus v,t)) =ᶠ[𝓝 0] tower ∘ P:=by
  have ht:Tendsto P (𝓝 0) (𝓝 (axis v)):=X.home ▸ X.smooth.continuousAt.tendsto
  filter_upwards [ht.eventually (s.sheet_eq k hq)] with t ht
  rw [go,comp_apply,step_zero,ht,comp_apply]

theorem swing (hn:¬Wet v) (hy:y<0) (he:(decode v).R y=0):
    ∀ᶠ z:(Key×ℝ)×ℝ in 𝓝 ((locus v,0),y),0<z.1.2 → (decode (s.go X z.1)).R z.2 < (decode (s.map z.1.1)).R z.2:=by
  have hg:(fun t=>(decode (s.go X (locus v,t))).R y) =ᶠ[𝓝 0] (fun t=>(decode (tower (P t))).R y):=
    (s.moves k hq X).mono fun t hh=>congrArg (fun u=>(decode u).R y) hh
  have hv:deriv (fun t=>(decode (s.go X (locus v,t))).R y) 0<0:=hg.deriv_eq.trans_lt (X.fall hn y hy he)
  let W(z:(Key×ℝ)×ℝ):=(z.1.1,z.2)
  let G(z:(Key×ℝ)×ℝ):=(decode (s.go X (W z))).R z.1.2
  have hm:ContDiffAt ℝ 1 W ((locus v,y),0):=by unfold W;fun_prop
  have hl:ContDiffAt ℝ 1 (fun z=>(s.go X (W z),z.1.2)) ((locus v,y),0):=
    ((s.smooth k X).comp (f:=W) ((locus v,y),0) hm).prodMk (by fun_prop)
  have ha:ContDiffAt ℝ 1 (fun z:Site×ℝ=>(decode z.1).R z.2) (s.go X (locus v,0),y):=by
    rw [s.at_zero k hq X];have hn:=hy.ne;have hq:=k.q
    unfold Params.R Params.xNull decode;fun_prop (disch:=positivity)
  have hb:ContDiffAt ℝ 1 G ((locus v,y),0):=ha.comp (f:=fun z=>(s.go X (W z),z.1.2)) ((locus v,y),0) hl
  have hc:ContinuousAt (fun z:(Key×ℝ)×ℝ=>((z.1.1,z.2),z.1.2)) ((locus v,0),y):=by fun_prop
  filter_upwards [hc.eventually (growth hb.neg (by simpa [G,W] using neg_pos.mpr hv))] with z ht hp
  have hh:=neg_lt_neg_iff.mp (ht hp)
  change (decode (s.go X z.1)).R z.2 < (decode (s.go X (z.1.1,0))).R z.2 at hh
  rwa [s.begin] at hh

theorem wet:∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),Damp (s.map z.1) → 0<z.2 → Wet (s.go X z):=by
  by_cases hh:Wet v
  · exact ((s.tends k hq X).eventually (hh.near k.q)).mono fun _ he _ _=>he
  have hp:∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),∀ y∈Icc (-1) 0,Rpoly (decode (s.map z.1)) y≤0 → 0<z.2 → Wet (s.go X z):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    rcases le_or_gt (Rpoly (decode v) y) 0 with he|he
    swap
    · have ht:Tendsto (fun z:(Key×ℝ)×ℝ=>(s.map z.1.1,z.2)) (𝓝 ((locus v,0),y)) (𝓝 (v,y)):=
        ((s.upto k hq).comp continuousAt_fst.fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
      filter_upwards [ht.eventually ((poly_smooth k.q).eventually_const_lt he)] with z hk he
      exact (hk.not_ge he).elim
    obtain ⟨hy,he⟩:=k.well.poly hy.2 he
    filter_upwards [s.swing k hq X hh hy (he.antisymm ((k.well.well hh).opposite y hy)),
      continuousAt_snd.eventually_lt_const hy] with z ht hy he hp
    rw [Rpoly_eq _ hy.ne] at he
    exact ⟨_,hy,(ht hp).trans_le (nonpos_of_mul_nonpos_left he (sq_pos_of_neg hy))⟩
  filter_upwards [hp] with z ht hd
  obtain ⟨y,hy,hp⟩:=hd
  exact ht y hy hp
theorem lower {c:Knot v} (p:Board v c) (hd:deriv (p.gap ∘ tower ∘ P) 0<0):
    ∀ᶠ z:Key×ℝ in 𝓝 (locus v,0),0<z.2 → p.gap (s.go X z)<p.gap (s.map z.1):=by
  have hp:ContDiffAt ℝ 1 p.gap (s.go X (locus v,0)):=by rw [s.at_zero k hq X];exact p.analytic.contDiffAt
  have hf:ContDiffAt ℝ 1 (fun w=> -p.gap (s.go X w)) (locus v,0):=(hp.comp _ (s.smooth k X)).neg
  have he:(fun t=>p.gap (s.go X (locus v,t))) =ᶠ[𝓝 0] p.gap ∘ tower ∘ P:=
    (s.moves k hq X).mono fun _ h=>congrArg p.gap h
  have hi:0<deriv (fun t=> -p.gap (s.go X (locus v,t))) 0:=by
    rw [←he.deriv_eq] at hd
    simpa using neg_pos.mpr hd
  filter_upwards [growth hf hi] with z hg ht
  exact neg_lt_neg_iff.mp (by simpa only [s.begin] using hg ht)
end Solve
end Patch

end Chambers.Sct.Jump.Shoal
