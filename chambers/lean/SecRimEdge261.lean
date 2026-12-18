import SecBorder261

/-! A transverse chart shows that the approaching
two-orbit intervals all give the same component locally
at a zero of the first quantity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
variable {P Q : Base} {f g : Coeff}

def Holds (P : Base) (f : Coeff) := ∀ᶠ Q in 𝓝 P, Q.first<0 → Q.Carry f

theorem Holds.join (h : P.Holds f) (k : P.Holds g) (he : P.Edge) : JoinedIn U f g := by
  obtain ⟨Q,hf,h,k⟩ := (he.arrive.and_eventually (h.and k)).exists
  exact (h hf).join (k hf)

theorem Holds.prepend (h : P.Holds g) (k : JoinedIn U f g) : P.Holds f :=
  h.mono fun _ h hw => (h hw).prepend k

theorem Holds.near (h : P.Holds f) : ∀ᶠ Q in 𝓝 P, Q.Holds f := eventually_eventually_nhds.mpr h

theorem Edge.holds (h : P.Edge) : ∃ f,P.Holds f := by
  let ψ := fun w : Base × ℝ => w.1.dial w.2
  have hu : ContinuousAt ψ (P,0) := cont_dial h.slope
  have he : ψ (P,0)=P := by change P.dial 0=P;rw [←h.zero,dial_id]
  have hh : Tendsto ψ (𝓝 (P,0)) (𝓝 P) := by simpa only [he] using hu.tendsto
  obtain ⟨N,hN,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (hh.eventually h.works)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hN (cont_slope.continuousAt.eventually_ne h.slope))
  obtain ⟨s,t,hst,hst'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let A := Metric.ball P r ×ˢ Ioo s 0
  have ha : IsPreconnected A := (convex_ball P r).isPreconnected.prod isPreconnected_Ioo
  have hc : ContinuousOn ψ A := fun z hz => (cont_dial (hball hz.1).2).continuousWithinAt
  have hk : ∀ z∈A,(ψ z).Ready := by
    intro z hz
    apply hsub (show z∈N ×ˢ V from ⟨(hball hz.1).1,hst' ⟨hz.2.1,hz.2.2.trans hst.2⟩⟩)
    change (z.1.dial z.2).first<0
    rw [dial_first (hball hz.1).2]
    exact hz.2.2
  obtain ⟨v,hv,hv'⟩ := exists_between hst.1
  have hw : (P,v)∈A := ⟨Metric.mem_ball_self hr,hv,hv'⟩
  obtain ⟨f,hf⟩ := (hk _ hw).carry
  refine ⟨f,?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hr,cont_first.continuousAt.eventually_const_lt (hst.1.trans_eq h.zero.symm)]
    with Q hq hq' hn
  have hh := (carry_line ha hc hk hw (show (Q,Q.first)∈A from ⟨hq,hq',hn⟩)).mp hf
  simpa only [ψ,dial_id] using hh

theorem Holds.transfer (h : P.Holds f) {W : Set Base} (hw : IsPreconnected W)
    (hh : ∀ R∈W,R.Edge) (hp : P∈W) (hq : Q∈W) : Q.Holds f := by
  let : PreconnectedSpace W := Subtype.preconnectedSpace hw
  let a := fun x : W => x.1.Holds f
  have he : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq a).mpr
    intro x
    obtain ⟨b,hb⟩ := (hh x x.2).holds
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hb.near] with y hy
    exact propext ⟨fun h => hb.prepend (h.join hy (hh y y.2)),fun h => hy.prepend (h.join hb (hh x x.2))⟩
  exact (he.apply_eq_of_preconnectedSpace ⟨P,hp⟩ ⟨Q,hq⟩).mp h

theorem holds_line {X : Type*} [TopologicalSpace X] {Z : X → Base} {W : Set X}
    (hw : IsPreconnected W) (hc : ContinuousOn Z W) (hr : ∀ x∈W,(Z x).Edge)
    {x y : X} (hx : x∈W) (hy : y∈W) : (Z x).Holds f ↔ (Z y).Holds f := by
  have kk : ∀ Q∈Z '' W,Q.Edge := by rintro _ ⟨u,hu,rfl⟩;exact hr _ hu
  have hh := hw.image Z hc
  exact ⟨fun h => h.transfer hh kk (mem_image_of_mem _ hx) (mem_image_of_mem _ hy),
    fun h => h.transfer hh kk (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)⟩

theorem Edge.limits (he : P.Edge) (h : ∃ᶠ Q in 𝓝 P,Q.first<0 ∧ Q.Carry f) : P.Holds f := by
  obtain ⟨g,hg⟩ := he.holds
  obtain ⟨Q,⟨hn,hf⟩,h⟩ := (h.and_eventually hg).exists
  exact hg.prepend (hf.join (h hn))

end Chambers.SecPair.Base
