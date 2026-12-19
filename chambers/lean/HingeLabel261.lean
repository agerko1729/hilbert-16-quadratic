import HingeRouteNear261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {T R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
structure Active (f:Coeff):Prop extends Land f where
  warm:0≤tr f 0
  qualifies:∀d> (0:ℝ),∀T,Route (leg f 1 d) T→∃s∈Icc 0 T,Down (leg f 1 d s) 0
def Here (f a:Coeff) (d T:ℝ):=∃s∈Ioo 0 T,Pair (leg f 1 d s) 0 ∧ Cove (leg f 1 d s) a
def Label (f a:Coeff) (d:ℝ):=∃T,Route (leg f 1 d) T ∧ Here f a d T
def Beam (f a:Coeff):=∀ᶠd in 𝓝[>] (0:ℝ),Label f a d
theorem Route.across (h:Route P T) (hs:s∈Icc 0 T) (ht:t∈Icc 0 T) (hh:0<tr (P s) 0) (hk:0<tr (P t) 0)
    (hi:Pair (P s) 0) (hj:Pair (P t) 0):Cove (P s) a ↔ Cove (P t) a:=by
  wlog hl:s≤t generalizing s t
  · exact (this ht hs hk hh hj hi (le_of_not_ge hl)).symm
  let S:=P '' Icc s t
  have hc:IsPreconnected S:=isPreconnected_Icc.image _ h.cont.continuousOn
  have hf:∀g∈S,Patch g:=by
    rintro g ⟨u,hu,rfl⟩;exact h.interval hs ht hh hi hj hu
  have hx:P s∈S:=mem_image_of_mem _ ⟨le_rfl,hl⟩
  have hy:P t∈S:=mem_image_of_mem _ ⟨hl,le_rfl⟩
  exact ⟨Hinge.across hc hf hx hy,Hinge.across hc hf hy hx⟩
theorem Active.here (h:Active f) (hd:0<d) (hr:Route (leg f 1 d) T):∃a,Here f a d T:=by
  obtain ⟨s,hs,hp⟩:=h.qualifies d hd T hr
  obtain ⟨t,ht,hq⟩:=hr.start hs hp
  have hl:Guide (leg f 1 d t) 0:=(hr.land t (Ioo_subset_Icc_self ht)).guide (hr.strong t ⟨ht.1,ht.2.le⟩)
  obtain ⟨a,ha⟩:=(hq.patch hl).cove
  exact ⟨a,t,ht,hq,ha⟩
theorem Label.join (h:Label f a d) (k:Label f b d):JoinedIn U a b:=by
  obtain ⟨T,ha,t,ht,hi,hc⟩:=h
  obtain ⟨R,hb,s,hs,hj,he⟩:=k
  have hx:=ha.strong t ⟨ht.1,ht.2.le⟩
  have hy:=hb.strong s ⟨hs.1,hs.2.le⟩
  have hp:=hj.patch ((hb.land s (Ioo_subset_Icc_self hs)).guide hy)
  have hu:Cove (leg f 1 d s) a:=by
    rcases le_total R T with hl|hl
    · exact (ha.across (Ioo_subset_Icc_self ht) ⟨hs.1.le,hs.2.le.trans hl⟩ hx hy hi hj).mp hc
    exact (hb.across ⟨ht.1.le,ht.2.le.trans hl⟩ (Ioo_subset_Icc_self hs) hx hy hi hj).mp hc
  exact hu.join he hp
theorem Here.pass (h:Here f a d T) (ha:JoinedIn U a b):Here f b d T:=by
  obtain ⟨s,hs,hi,hc⟩:=h;exact ⟨s,hs,hi,hc.pass ha⟩
theorem Here.near (h:Here f a d T) (he:Pinned f):∀ᶠq in 𝓝 (f,d),Here q.1 a q.2 T:=by
  obtain ⟨t,ht,hp,hj⟩:=h
  have hc:Continuous (fun q:Coeff×ℝ=>leg q.1 1 q.2 t):=leg_cont continuous_fst 1 continuous_snd continuous_const
  filter_upwards [(hc.tendsto (f,d)).eventually (hp.near (he.leg _ _ _).1),
    (hc.tendsto (f,d)).eventually hj.near] with q hp hj
  exact ⟨t,ht,hp,hj⟩
theorem Land.active (h:Land f) (ht:0≤tr f 0) (hd:Down f 0):Active f:=
  ⟨h,ht,fun d _ T h'=>⟨0,⟨le_rfl,h'.pos.le⟩,by simpa only [leg,base] using hd⟩⟩

end Chambers.Hinge
