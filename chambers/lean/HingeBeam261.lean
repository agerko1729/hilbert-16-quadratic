import HingeLabel261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {T R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
theorem Beam.pass (h:Beam f a) (hj:JoinedIn U a b):Beam f b:=
  h.mono fun _ ⟨T,ht,he⟩=>⟨T,ht,he.pass hj⟩
theorem Beam.join (h:Beam f a) (hh:Beam f b):JoinedIn U a b:=by
  obtain ⟨_,hv,hu⟩:=(h.and hh).exists
  exact hv.join hu
theorem Active.span (h:Active f) (hv:∀d∈Ioo 0 ε,Route (leg f 1 d) T)
    (hs:s∈Ioo 0 ε) (hh:Here f a s T):Beam f a:=by
  have ha:∀x∈Ioo 0 ε,∀ᶠy in 𝓝[Ioo 0 ε] x,Here f a y T ↔ Here f a x T:=by
    intro x hx
    obtain ⟨b,hb⟩:=h.here hx.1 (hv x hx)
    have hu:ContinuousAt (fun y:ℝ=>(f,y)) x:=by fun_prop
    filter_upwards [(hu.eventually (hb.near h.toLand.pin)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    have hj:Label f b x:=⟨T,hv x hx,hb⟩
    have hk:Label f b y:=⟨T,hv y hy',hy⟩
    exact ⟨fun he=>hb.pass (hk.join ⟨T,hv y hy',he⟩),fun he=>hy.pass (hj.join ⟨T,hv x hx,he⟩)⟩
  filter_upwards [Ioo_mem_nhdsGT (hs.1.trans hs.2)] with y hy
  exact ⟨T,hv y hy,walk isPreconnected_Ioo ha hs hy hh⟩
theorem Active.light (h:Active f):∃a,Beam f a:=by
  obtain ⟨T,_,ε,he,hl⟩:=h.toLand.lanes h.warm
  have hr:∀d∈Ioo 0 ε,Route (leg f 1 d) T:=hl.self_of_nhds h.toLand h.warm
  obtain ⟨s,hs,hk⟩:=exists_between he
  obtain ⟨a,ha⟩:=h.here hs (hr s ⟨hs,hk⟩)
  exact ⟨a,h.span hr ⟨hs,hk⟩ ha⟩
theorem Active.same (h:Active f) (a:Coeff):∀ᶠg in 𝓝 f,Active g→(Beam g a ↔ Beam f a):=by
  obtain ⟨T,_,ε,he,hl⟩:=h.toLand.lanes h.warm
  have hr:∀d∈Ioo 0 ε,Route (leg f 1 d) T:=hl.self_of_nhds h.toLand h.warm
  obtain ⟨s,hs,hk⟩:=exists_between he
  obtain ⟨b,hb⟩:=h.here hs (hr s ⟨hs,hk⟩)
  have hu:ContinuousAt (fun y:Coeff=>(y,s)) f:=by fun_prop
  have hj:=h.span hr ⟨hs,hk⟩ hb
  filter_upwards [hl,hu.eventually (hb.near h.toLand.pin)] with g hl hk' hg
  have hh:=hg.span (hl hg.toLand hg.warm) ⟨hs,hk⟩ hk'
  exact ⟨fun he=>hj.pass (hh.join he),fun he=>hh.pass (hj.join he)⟩
theorem connect {X:Type*} [TopologicalSpace X] {S:Set X} (h:IsPreconnected S)
    {P:X→Coeff} (hc:ContinuousOn P S) (ht:∀x∈S,Active (P x)) {x y:X}
    (hx:x∈S) (hy:y∈S) (he:Beam (P x) a):Beam (P y) a:=by
  apply walk h (D:=fun x=>Beam (P x) a) _ hx hy he
  intro s hs
  filter_upwards [(hc s hs).eventually ((ht s hs).same a),self_mem_nhdsWithin] with u hu hk
  exact hu (ht u hk)
theorem Land.beam (h:Land f) (ht:0<tr f 0) (hp:Pair f 0) (hh:Cove f a):Beam f a:=by
  obtain ⟨T,_,ε,he,hl⟩:=h.lanes ht.le
  filter_upwards [Ioo_mem_nhdsGT he] with d hd
  have hv:=hl.self_of_nhds h ht.le d hd
  have hz:leg f 1 d 0=f:=base ..
  obtain ⟨t,hu,hp'⟩:=hv.start ⟨le_rfl,hv.pos.le⟩ (by rw [hz];exact hp.down)
  refine ⟨T,hv,t,hu,hp',?_⟩
  exact (hv.across ⟨le_rfl,hv.pos.le⟩ (Ioo_subset_Icc_self hu) (by rwa [hz]) (hv.strong t ⟨hu.1,hu.2.le⟩)
    (by rwa [hz]) hp').mp (by rwa [hz])

end Chambers.Hinge
