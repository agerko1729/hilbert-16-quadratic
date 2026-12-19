import PorticoGraft261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model)
namespace Tree
variable {H:Signed (field (model u)) 0} (k:Tree H) (B:Half H)
lemma grows (h:Data.Tower u) (hv:Data.heat u= -(1/5)):
    ∃r>0,∀ᶠz in 𝓝 (((model u,0),0):Leaf×ℝ),Bud H z.1→0<z.2→∀x∈Ico 0 r,seed B (z.1,x)<seed B (k.aim z,x):=by
  let F:=fun z:(Leaf×ℝ)×ℝ=>seed B (k.aim (z.1.1,z.2),z.1.2)
  let b:Leaf:=(model u,0)
  have hs:ContDiffAt ℝ 1 F ((b,0),0):=by
    let K:=fun z:(Leaf×ℝ)×ℝ=>(k.aim (z.1.1,z.2),z.1.2)
    have hF:ContDiff ℝ ω (fun z:(Leaf×ℝ)×ℝ=>(z.1.1,z.2)):=by fun_prop
    have hT:ContDiff ℝ ω (fun z:(Leaf×ℝ)×ℝ=>z.1.2):=by fun_prop
    have hK:AnalyticAt ℝ K ((b,0),0):=(k.smooth_at.comp_of_eq (x:=((b,0),0)) hF.contDiffAt.analyticAt rfl).prod hT.contDiffAt.analyticAt
    have hi:K ((b,0),0)=(b,0):=by simp [K,b]
    have hj:ContDiffAt ℝ 1 (seed B) (K ((b,0),0)):=hi.symm ▸ seed_smooth B (weak u) Data.zero
    exact ContDiffAt.comp (f:=K) (g:=seed B) ((b,0),0) hj hK.contDiffAt
  have hh:(fun t=>F ((b,0),t))=ᶠ[𝓝 0] fun t=>seed B (boost (b,t),0):=by
    filter_upwards [k.flat] with t ht;exact congrArg (fun a=>seed B (a,0)) ht
  have hm:=advance hs (hh.deriv_eq.symm ▸ boost_rate h hv B)
  have hc:Continuous (fun z:(Leaf×ℝ)×ℝ=>((z.1.1,z.2),z.1.2)):=by fun_prop
  obtain ⟨r,hr,hv⟩:=FourCycles.Confinement.prod_radius ((hc.tendsto ((b,0),0)).eventually hm)
  refine ⟨r,hr,?_⟩
  filter_upwards [hv,continuousAt_fst.eventually k.start] with z hz hs hb ht x hx
  have hi:=hz x (by rw [abs_of_nonneg hx.1];exact hx.2) ht
  change seed B (k.aim (z.1,0),x)<_ at hi
  rw [hs hb] at hi;exact hi
lemma safe (h:Data.Tower u) (hv:Data.heat u= -(1/5)) (hc:¬circuit (model u)) (hn:¬neutral (model u)):
    ∀ᶠz in 𝓝 (((model u,0),0):Leaf×ℝ),Alone z.1.1→Hit z.1.1 z.1.2→
    k.aim (z.1,0)=z.1 ∧ (0<z.2→Ruddy (k.aim z).1 ∧ (k.aim z).1∈U):=by
  obtain ⟨B⟩:=FourCycles.Confinement.Hopf.build_half H (weak u)
  obtain ⟨R,hR,hr⟩:=k.grows B h hv
  obtain ⟨S,hS,hs⟩:=berries B (weak u) Data.zero
  let r:=min R S
  have ht:0<r:=lt_min hR hS
  have hm:=uniform (Data.yard h.base) hc hn ht
  have hh:∀ᶠv:Leaf in 𝓝 (model u,0),v.2<r ∧ (vel v.1 0=0→Berry B r v):=by
    filter_upwards [hs,continuousAt_snd.eventually_lt_const ht] with v hv ht
    exact ⟨ht,fun h=>(hv h).le (min_le_right ..)⟩
  filter_upwards [continuousAt_fst.eventually (hh.and k.start),k.limit.eventually hh,k.limit.fst_nhds.eventually hm,
    hr,k.holds] with z hi hv hm hg he h₁ h₂
  obtain ⟨⟨ht,hb⟩,hs⟩:=hi
  have h₃:=hb h₁.room.zero
  have h₄:=h₃.bud h₂ ht h₁.room.zero
  refine ⟨hs h₄,fun ho=>?_⟩
  have ha:=he h₄
  have hl:Green B r (k.aim z):=fun x hx=>(h₃.ripe h₁ h₂ ht x hx).trans (hg h₄ ho _ ⟨hx.1,hx.2.trans_le (min_le_left ..)⟩)
  obtain ⟨h₁,h₂⟩:=(hv.2 ha.1).healthy ha hv.1 hl
  exact ⟨h₁,hm h₁ h₂⟩
include k in
lemma elevate (h:Data.Tower u) (hv:Data.heat u= -(1/5)) (hc:¬circuit (model u)) (hn:¬neutral (model u))
    (ho:Solo f) (hb:Border f (model u)):
    ∀ᶠt in 𝓝[>] (0:ℝ),Border f (model (shoot u t)):=by
  let b:Leaf:=(model u,0)
  obtain ⟨T,hT,hh⟩:=Ascend.Motion.duration ((k.safe h hv hc hn).and k.smooth_at.eventually_analyticAt)
  have he:=high_entry h hv ho hb
  filter_upwards [k.flat.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT hT] with t ht ht'
  have hm:t∈Icc (0:ℝ) T:=⟨ht'.1.le,ht'.2.le⟩
  let G:=fun v:Leaf=>(k.aim (v,t)).1
  have hi:Tendsto G (𝓝 b) (𝓝 (model (shoot u t))):=by
    have hd:ContinuousAt G b:=(hh.self_of_nhds _ hm).2.continuousAt.fst.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
    have hz:G b=model (shoot u t):=congrArg Prod.fst (ht.trans (boost_model ..))
    exact hz ▸ hd.tendsto
  apply hi.frequently
  refine (he.and_eventually hh).mono ?_
  rintro v ⟨⟨ha,hj,hg⟩,hi⟩
  obtain ⟨hs,hh⟩:=(hi _ hm).1 ha hg
  let L:=fun s:ℝ=>(k.aim (v,s)).1
  have h₀:L 0=v.1:=congrArg Prod.fst hs
  have hL:ContinuousOn L (Icc 0 T):=fun s hs=>
    ((hi s hs).2.continuousAt.fst.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have hU:L '' Icc 0 T⊆U:=by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with rfl|hp
    · rw [h₀];exact ha.reg
    exact (((hi s hs).1 ha hg).2 hp).2
  have he:0∈Icc (0:ℝ) T:=⟨le_rfl,hT.le⟩
  have hp:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,he⟩).image' hL
  have hx:JoinedIn U (L 0) (L t):=(hp.joinedIn _ (mem_image_of_mem L he) _ (mem_image_of_mem L hm)).mono hU
  rw [h₀] at hx
  exact ⟨(hh ht'.1).1.1,(hh ht'.1).1.2,hj.trans hx⟩
end Tree
end Local
end Chambers.Portico
