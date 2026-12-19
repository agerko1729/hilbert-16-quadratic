import SkiesJetRect261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
open Chambers.Affine Wheel Trine
variable {C:ℝ} {q:Space} {S₀:Set Space}
variable (P:Table) (h:P.Aligned) (hc:0<C) (ho:P.Opened) (hb:P.h=P.B)
theorem heat_c {x:Plane} (hx:0<x.1):ContinuousAt P.heat x:=by
  have hu:ContinuousAt (fun y:Plane=>y.1^P.p) x:=continuousAt_fst.rpow_const (.inl hx.ne')
  have he:ContinuousAt (fun y:Plane=>Patch.primitive P.p P.point y.1) x:=
    ((Patch.fixed (x:=P.point) P.power _ hx).continuousAt).comp continuousAt_fst
  unfold heat arg speed cost;fun_prop
theorem cell_c (hy:0<q.2) (hx:0<(cell C q).1):ContinuousAt (cell C) q:=by
  have hi:ContinuousAt (fun p:Space=>rect C (affine p)) q:=by
    unfold rect affine;fun_prop (disch:=positivity)
  exact (site_c hx).continuousAt.comp (f:=fun p:Space=>rect C (affine p)) hi
include hc ho in
theorem model_sheet:Sheet (P.model C):=by
  have he:0<J (P.model C):=(P.opened hc).mp ho
  refine ⟨P.pos hc,P.weak hc,(gapJ (P.pos hc)).mpr ?_⟩
  unfold J at he;linarith only [he,one_div_pos.mpr (posU (P.pos hc))]
include hc ho in
theorem inner_space (hr:Ribbon (P.model C).f (P.model C).q S₀) (hq:q∈S₀):
    0<q.2 ∧ (cell C q).1∈Ioc 0 P.B:=by
  have hv:=P.model_sheet hc ho
  have he:0<q.2:=by
    rcases hr with ⟨z,T,hz,_,rfl⟩|⟨N,hn,rfl⟩
    · obtain ⟨t,rfl⟩:=hq;exact hz.interior t
    exact (is_finite hv.h hn hv.hs).1 q hq
  rw [first_cell]
  have ha:=hv.h.roofQ hr hq
  rw [(P.coords C).2] at ha
  exact ⟨he,div_pos (div_pos he (hv.h.rotQ hr hq)) hc,(div_le_iff₀ hc).mpr (by rwa [mul_comm])⟩
include h hc ho hb
theorem balance (hr:Ribbon (P.model C).f (P.model C).q S₀):
    LineBridge.Charge (P.model C).f S₀ (P.heat ∘ cell C) (fun q=>C*q.2*P.burn (cell C q)):=by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨hy,hx⟩:=P.inner_space hc ho hr hq
    exact (P.heat_c hx.1).comp (cell_c hy hx.1)
  · intro z t hv ht
    obtain ⟨hy,hx⟩:=P.inner_space hc ho hr hv
    exact P.dheat hx.1 (P.dcell h hc ht hy hx.1)
  intro q hq
  obtain ⟨hy,hx⟩:=P.inner_space hc ho hr hq
  have he:=P.gap_nonneg h ho hb hx
  unfold burn;positivity

theorem excludes (hr:Ribbon (P.model C).f (P.model C).q S₀):False:=by
  obtain ⟨q,hq,t,ht,he⟩:=hr.ray (show ((-1,1):Plane)≠0 by simp)
  obtain ⟨hy,hx⟩:=P.inner_space hc ho hr hq
  rw [(P.model C).zenith] at he
  change Sense.vector (-C,1/C) q=t • (-1,1) at he
  have ha:=congrArg Prod.fst he
  have hb':=congrArg Prod.snd he
  simp [Sense.vector] at ha hb'
  have hl:(affine q).1< -C:=(div_lt_iff₀ hy).mpr (by linarith only [ha,ht])
  have hu:1<C*(affine q).2:=by
    change 1<C*(q.1.2/q.2)
    rw [←mul_div_assoc];apply (lt_div_iff₀ hy).mpr
    field_simp at hb';linarith only [hb',mul_pos hc ht]
  have h₁:(cell C q).1<1:=by
    unfold cell site rect;dsimp only;rw [show 1+(C*(affine q).2-1)=C*(affine q).2 by ring]
    exact (div_lt_one (zero_lt_one.trans hu)).mpr hu
  have h₂:(cell C q).2<0:=by
    change (affine q).1/C+1-1+(cell C q).1<0
    have he:(affine q).1/C< -1:=(div_lt_iff₀ hc).mpr (by simpa using hl)
    linarith only [h₁,he]
  have hf:=P.gap_pos h ho hb ⟨hx.1,h₁.trans P.gt⟩ h₁.ne
  have hv:P.speed (cell C q)<0:=mul_neg_of_pos_of_neg (mul_pos hx.1 (Real.rpow_pos_of_pos hx.1 _)) h₂
  have hz:0<C*q.2*P.burn (cell C q):=
    mul_pos (mul_pos hc hy) (mul_pos (mul_pos (mul_pos (sq_pos_of_pos P.H0_pos) (sq_pos_of_neg hv)) (Real.exp_pos _)) hf)
  exact hz.ne' ((P.balance h hc ho hb hr).ribbon hr hq)
theorem edge:Hopf.Clean (P.model C).f (P.model C).q:=by
  let w:=P.model C
  have hv:=P.model_sheet hc ho
  have hf:=weak_turns hv.h hv.ht
  refine ⟨hv.h.zn.2.1,hv.h.marked.2.1.2,hv.ht,hv.h.regular_roots,hv.h.chart.infty.1,?_,?_,
    fun p hp hd ht=>weak_unique hv.h hf p ⟨hp,hd,ht⟩⟩
  · intro hn;obtain ⟨N⟩:=network_of_circuit hn
    exact P.excludes h hc ho hb (.inr ⟨N,pivot hv.h hf N,rfl⟩)
  intro z T hz
  obtain ⟨u,H,hH,he,hr⟩:=Trine.Data.Roots.ribbon_lift hz.projects hv.h.zn.2.1 (wraps hv.h hf _ hz.projects)
  exact P.excludes h hc ho hb hr
end Chambers.Skies.Median.Jet.Table