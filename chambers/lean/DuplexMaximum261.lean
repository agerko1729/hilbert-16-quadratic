import DuplexBias261

/-! A maximal neutral obstruction can be chosen strong.
This avoids weak-limit comparisons in the single-pair
coverage problem. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
variable {p : Params} {v w : Plane}

def admitted (p : Params) := {w∈sheet p | Hub (slide p w) ∧ JoinedIn U (model p) (F p w)}
def hits (p : Params) := {w∈sheet p | Hub (slide p w) ∧ Nonempty (Neutral (slide p w)) ∧ w∈closure (admitted p)}

theorem nominal (h : Start p) : (0:Plane)∈admitted p := by
  refine ⟨⟨⟨le_rfl,h.long.le⟩,show (0:ℝ)≤0 from le_rfl⟩,?_,?_⟩
  · rw [start];exact h.toHub
  rw [F,start];exact JoinedIn.refl h.regular

theorem over_wall (h : Start p) (hw : w∈admitted p) : ∃v∈hits p,v.1=w.1 := by
  let r := slide p w
  have hr : ¬Reached r := fun he => h.lost (he.pre hw.2.2)
  obtain ⟨y,hy,hu,he⟩ := hw.2.1.obstacle (h.side hw.1) hw.2.2.target_mem hr
  let k : ℝ → Plane := fun y => (w.1,w.2+(y-r.j))
  have eq (y : ℝ) : slide p (k y)=rise r y := by
    unfold k
    rw [bump,show (slide p w).j+(y-r.j)=y by unfold r;ring]
  have hv (u : ℝ) (hv : r.j≤u) : k u∈sheet p ∧ Hub (slide p (k u)) :=
    ⟨⟨hw.1.1,add_nonneg hw.1.2 (sub_nonneg.mpr hv)⟩,by rw [eq];exact hw.2.1.rises hv⟩
  have ht : ∀ᶠ x in 𝓝[<] y,k x∈admitted p := by
    filter_upwards [Ioo_mem_nhdsLT hy.1] with x hx
    obtain ⟨ht,hx'⟩ := hv _ hx.1.le
    refine ⟨ht,hx',?_⟩
    rw [F,eq]
    exact hw.2.2.trans (he _ ⟨hx.1.le,hx.2⟩)
  have hc : Continuous k := by unfold k;fun_prop
  obtain ⟨hv,hq⟩ := hv y hy.1.le
  exact ⟨k y,⟨hv,hq,by rwa [eq],mem_closure_of_tendsto ((hc.tendsto y).mono_left nhdsWithin_le_nhds) ht⟩,rfl⟩

def gate (p : Params) := cap p*((deadline p-p.C)*(cap p+1)+(1+p.A)*deadline p)
theorem bound (h : Start p) (hw : w∈hits p) : w.2≤gate p := by
  obtain ⟨v⟩ := hw.2.2.1
  obtain ⟨b,hb,hd,hq⟩ := v.domain hw.2.1
  have ha : 0<cap p := by unfold cap;linarith only [h.A]
  apply ((h.level hw.1).trans (intercept (h.slide hw.1) hb hd hq)).le.trans
  unfold limit gate
  rw [abs_of_nonneg (h.side hw.1),delta_slide h.toHub.toBay]
  change cap p*(-(p.C+ -w.1*1)*(cap p+1)+(1+p.A)*(deadline p-w.1)) ≤ _
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith only [mul_le_mul_of_nonneg_right hw.1.1.2 (add_pos ha zero_lt_one).le,
    mul_nonneg (add_pos zero_lt_one h.A).le hw.1.1.1]

theorem closed_hits (h : Start p) : IsClosed (hits p) := by
  apply isClosed_of_closure_subset
  intro w hw
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hw
  have hu : w∈sheet p := (isClosed_Icc.prod isClosed_Ici).mem_of_tendsto ht
    (Eventually.of_forall (fun n => (hv n).1))
  let g := fun n => (hv n).2.2.1.some
  have hs := ((field_cont p).tendsto _).comp ht
  have hi : Hub (slide p w) := limit_hub (h.slide hu) (hu.2.trans_lt (h.level hu))
    (fun i => (hv i).2.1) g (((coeff_cont p).tendsto _).comp ht) hs tendsto_const_nhds
  have hr : F p w∉U := open_U.isClosed_compl.mem_of_tendsto hs (Eventually.of_forall (fun i => (g i).not_valid))
  exact ⟨hu,hi,hi.blocked (h.side hu) hr,isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall (fun n => (hv n).2.2.2))⟩

theorem compact_hits (h : Start p) : IsCompact (hits p) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (closed_hits h)
    (show hits p⊆Icc 0 (deadline p) ×ˢ Icc 0 (gate p) from fun _ hw => ⟨hw.1.1,hw.1.2,bound h hw⟩)

structure Last (p : Params) (w : Plane) : Prop extends Start p where
  blocked : w∈hits p
  before : w.1<deadline p
  maximal : ∀ v∈admitted p,v.1≤w.1

theorem maximize (h : Start p) : ∃w,Last p w := by
  obtain ⟨v,hv,_⟩ := over_wall h (nominal h)
  obtain ⟨w,hw,he⟩ := (compact_hits h).exists_isMaxOn ⟨v,hv⟩ continuous_fst.continuousOn
  refine ⟨w,h,hw,?_,?_⟩
  · apply hw.1.1.2.lt_of_ne
    intro hn
    obtain ⟨u⟩ := hw.2.2.1
    obtain ⟨b,hb,_,hs⟩ := u.domain hw.2.1
    have hf : 0<diff (slide p w) := div_pos (sub_pos.mpr (asymmetric hb hs)) (add_pos zero_lt_one h.A)
    rw [delta_slide h.toHub.toBay,hn,sub_self,mul_zero] at hf
    exact lt_irrefl _ hf
  intro u hu
  obtain ⟨v,hv,hv'⟩ := over_wall h hu
  exact hv' ▸ he hv
end Chambers.Fence.Two
