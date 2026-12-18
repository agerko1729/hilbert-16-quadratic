import CrowdSecEdge261

/-! A transverse chart shows that the approaching
two-orbit intervals all give the same component locally
at a zero of the first quantity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open SecPair.Base
variable {P Q : SecPair.Base} {f g : Coeff}

theorem Edge.arrive (h : Edge P) : ∃ᶠ Q in 𝓝 P, Q.first<0 := by
  have hv := dial_limit P
  rw [h.2.2] at hv
  apply (hv.mono_left (nhdsWithin_le_nhds (s:=Iio 0))).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with s hs
  rwa [dial_first h.side.2.2.ne']

def Holds (P : SecPair.Base) (f : Coeff) := ∀ᶠ Q in 𝓝 P, Q.first<0 → Carry Q f

theorem Holds.join (h : Holds P f) (k : Holds P g) (he : Edge P) : JoinedIn U f g := by
  obtain ⟨Q,hf,h,k⟩ := (he.arrive.and_eventually (h.and k)).exists
  exact (h hf).join (k hf)

theorem Holds.prepend (h : Holds P g) (k : JoinedIn U f g) : Holds P f :=
  h.mono fun _ h hw => (h hw).prepend k

theorem Holds.near (h : Holds P f) : ∀ᶠ Q in 𝓝 P, Holds Q f := eventually_eventually_nhds.mpr h

theorem Edge.holds (h : Edge P) : ∃ f,Holds P f := by
  let ψ := fun w : SecPair.Base × ℝ => w.1.dial w.2
  have hu : ContinuousAt ψ (P,0) := cont_dial h.side.2.2.ne'
  have he : ψ (P,0)=P := by change P.dial 0=P;rw [←h.2.2,dial_id]
  have hh : Tendsto ψ (𝓝 (P,0)) (𝓝 P) := by simpa only [he] using hu.tendsto
  obtain ⟨N,hN,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (hh.eventually h.works)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hN (cont_slope.continuousAt.eventually_ne h.side.2.2.ne'))
  obtain ⟨s,t,hst,hst'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let A := Metric.ball P r ×ˢ Ioo s 0
  have ha : IsPreconnected A := (convex_ball P r).isPreconnected.prod isPreconnected_Ioo
  have hc : ContinuousOn ψ A := fun z hz => (cont_dial (hball hz.1).2).continuousWithinAt
  have hk : ∀ z∈A,Ready (ψ z) := by
    intro z hz
    apply hsub (show z∈N ×ˢ V from ⟨(hball hz.1).1,hst' ⟨hz.2.1,hz.2.2.trans hst.2⟩⟩)
    change (z.1.dial z.2).first<0
    rw [dial_first (hball hz.1).2]
    exact hz.2.2
  obtain ⟨v,hv,hv'⟩ := exists_between hst.1
  have hw : (P,v)∈A := ⟨Metric.mem_ball_self hr,hv,hv'⟩
  obtain ⟨f,hf⟩ := (hk _ hw).carry
  refine ⟨f,?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hr,cont_first.continuousAt.eventually_const_lt (hst.1.trans_eq h.2.2.symm)]
    with Q hq hq' hn
  have hh := (carry_line ha hc hk hw (show (Q,Q.first)∈A from ⟨hq,hq',hn⟩)).mp hf
  simpa only [ψ,dial_id] using hh

theorem Holds.transfer (h : Holds P f) {W : Set SecPair.Base} (hw : IsPreconnected W)
    (hh : ∀ R∈W,Edge R) (hp : P∈W) (hq : Q∈W) : Holds Q f := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hw
  let a := fun x : W => Holds x.1 f
  have he : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hh x x.2).holds
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hb.near] with y hy
    exact propext ⟨fun h => hb.prepend (h.join hy (hh y y.2)),fun h => hy.prepend (h.join hb (hh x x.2))⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨P,hp⟩ ⟨Q,hq⟩).mp h

theorem Edge.limits (he : Edge P) (h : ∃ᶠ Q in 𝓝 P,Q.first<0 ∧ Carry Q f) : Holds P f := by
  obtain ⟨g,hg⟩ := he.holds
  obtain ⟨Q,⟨hn,hf⟩,h⟩ := (h.and_eventually hg).exists
  exact hg.prepend (hf.join (h hn))

theorem Holds.across (h : Holds P f) (k : Holds Q g) (a : Edge P) (b : Edge Q) : JoinedIn U f g :=
  (h.transfer Edge.connected.isConnected.isPreconnected (fun _ h=>h) a b).join k b
end Chambers.Fence.Crowd
