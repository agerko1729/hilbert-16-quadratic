import SctMenace261

/-! For one occupied signed sink a strong
    neutral orbit is the only remaining
    obstruction to reaching a matched germ. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Menace
open Wheel Chambers.Affine
open Node.Elliptic (Sole Trap Related)
variable {f g k : Coeff} {P : Base} {t s : ℝ}

theorem weak (v : P.Loose) (hz : P.z<0) (hp : P.first≠0)
    (hh : ∃ᶠ g in 𝓝 P.W,point f g P.W) (ho : (field f).cycles.encard=1) :
    Base.negativeAccess f:=by
  rcases lt_or_gt_of_ne hp with he|he
  · have ha : P.Calm:=⟨v,absence v hh he,he⟩
    have hr : P.Chosen f:=Hopf.approaches_of_frequent ha.available
      (hh.mono fun _ h=>⟨⟨h.1.sole.1,h.1.trace⟩,h.2.2⟩)
    exact ha.negative hz.le hr
  have hv:=v.op.valid (neg_pos.mpr hz)
  have hr:=hv.route (by rw [Base.op_first];exact neg_neg_of_pos he)
  rw [P.op_op] at hr
  obtain ⟨g,hg,ha,_⟩:=hh.exists
  have hc:=hg.forward ha ⟨hr.sole,hr.rotor,hr.inf,hr.leading⟩
  have ht : Constrict.Stored P.W:=⟨hr,hc.1,hc.2⟩
  exact v.absorb hz ⟨reach_of_frequent hh ht.localClass,ht⟩ ho

structure Touch (f : Coeff) where
  P : Base
  t : ℝ
  valid : P.Loose
  neg : P.z<0
  time : t∈Ioo 0 (P.stop 0)
  low : P.index<1/3
  failure : neutral (P.F 0 t)
  safe : ¬circuit (P.F 0 t)
  trapped : Trap (P.F 0 t)
  incoming : ∀ᶠ u in 𝓝[>] t,point f (P.F 0 u) (P.F 0 t)

theorem stop (v : P.Loose) (hz : P.z<0) (ht : t∈Ioo 0 (P.stop 0))
    (hj : JoinedIn U f (P.F 0 t)) (ho : (field f).cycles.encard=1)
    (hl : P.index<1/3) (hp : P.first≠0) : Base.negativeAccess f ∨ Nonempty (Touch f) := by
  let F:=P.F 0
  let T:=Icc 0 t ∩ ({0} ∪ F ⁻¹' Uᶜ)
  have hc:=P.continuousF 0
  have hT : IsCompact T:=isCompact_Icc.inter_right (isClosed_singleton.union (open_U.isClosed_compl.preimage hc))
  obtain ⟨s,⟨hs,hg⟩,hm⟩:=hT.exists_isGreatest ⟨0,⟨le_rfl,ht.1.le⟩,Or.inl rfl⟩
  have hu : s<t:=hs.2.lt_of_ne (by
    intro he
    rw [he] at hg
    exact hg.elim (fun e=>ht.1.ne' e) (fun h=>h hj.target_mem))
  have hU (x) (hx : x∈Ioc s t) : F x∈U:=by
    by_contra! hn; exact hx.1.not_ge (hm ⟨⟨hs.1.trans hx.1.le,hx.2⟩,.inr hn⟩)
  have hJ (x) (hx : x∈Ioc s t) : JoinedIn U f (F x):=by
    have hw:=((convex_Ioc (𝕜:=ℝ) s t).isPathConnected (nonempty_Ioc.mpr hu)).image hc
    apply hj.trans
    apply (hw.joinedIn _ (mem_image_of_mem F (right_mem_Ioc.mpr hu)) _ (mem_image_of_mem F hx)).mono
    rintro _ ⟨y,hy,rfl⟩;exact hU _ hy
  have hi : ∀ᶠ x in 𝓝[>] s,point f (F x) (F s):=by
    filter_upwards [show ∀ᶠ x in 𝓝[>] s,x∈Ioo s t from Ioo_mem_nhdsGT hu] with x hx
    have hj:=hJ _ ⟨hx.1,hx.2.le⟩
    exact ⟨start v hz ⟨hs.1.trans_lt hx.1,hx.2.trans ht.2⟩ hj ho,P.advance hx.1.le,hj⟩
  rcases hs.1.eq_or_lt with he|he
  · left
    have hs : F s=P.W:=by rw [←he];exact P.start _
    rw [hs] at hi
    apply weak v hz hp _ ho
    have hlim : Tendsto F (𝓝[>] s) (𝓝 P.W):=by rw [←hs];exact (hc.tendsto s).mono_left nhdsWithin_le_nhds
    exact hlim.frequently hi.frequently
  right
  have hstage:=stage v hz ⟨he.le,hu.trans ht.2⟩
  obtain ⟨hh,hH⟩:=(start v hz ht hj ho).forward (P.advance hu.le) hstage
  have htrace : 0<tr (P.F 0 s) 0:=by rw [Base.mark];positivity
  have hfinite:=(show Node.Source (P.F 0 s) 0 from ⟨hstage.sole.1,hstage.sole.2.1,htrace,hstage.sole.2.2⟩).goodFinite
  have hn : neutral (P.F 0 s):=by
    by_contra! hn;apply hg.resolve_left he.ne'
    exact (regular_iff _).mpr (fun e=>e.elim hfinite fun e=>e.elim hstage.inf fun e=>e.elim hn hh)
  exact ⟨⟨P,s,v,hz,⟨he,hu.trans ht.2⟩,hl,hn,hh,hH,hi⟩⟩
end Chambers.Sct.Menace
