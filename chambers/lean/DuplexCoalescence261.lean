import DuplexAnchor261
import DuplexVanish261

/-! Strong paired sinks continue all the way to the
zero-trace boundary along the straight intercept rise. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params launch)
open FourCycles.Confinement (disk_return periodic_fixed)
open FourCycles.One.Stable (Cross Drive)
open Two (model asRaw σ Bay spec)
variable {p : Params} {m n : Plane} {r t : ℝ}

theorem cross_limit {q : ℕ → Params} {a : ℕ → Plane} {u : ℕ → ℝ} {l : Ultrafilter ℕ}
    (h : Ends (asRaw p) m n) (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p)))
    (hm : Tendsto a l (𝓝 m)) (ha : ∀ i,Cross (q i) (a i) (u i)) :
    ∃r,Tendsto u l (𝓝 r) ∧ ((r=0 ∧ p.field.trace m=0) ∨ Cross p m r) := by
  have hp : ∀ᶠ i in (l : Filter ℕ), ∃G,(field (model (q i))).PeriodicOrbit G ∧ launch (a i) (u i)∈G :=
    Eventually.of_forall (fun i => ⟨_,(ha i).periodic,(ha i).launch_mem⟩)
  obtain ⟨x,hx,hk⟩ := Limit.periodic_point hf h.simple h.toOval.infinity h.free hp
  let r := x.1-m.1
  have hu : Tendsto u l (𝓝 r) := by simpa [launch,r] using hx.fst_nhds.sub hm.fst_nhds
  have hr := ge_of_tendsto hu (Eventually.of_forall (fun i => (ha i).ray.pos.le))
  have hy : x.2=m.2 := tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) hm.snd_nhds
  have hz : launch m r=x := by ext <;> simp [launch,r,hy]
  refine ⟨r,hu,?_⟩
  rcases hk with ⟨hk,hh⟩|⟨G,hG,hxG⟩
  · have he := h.upper x (hy.symm ▸ h.high.le) hk
    exact .inl ⟨by simp [r,he],(Ascend.trace _ _).trans (he ▸ hh)⟩
  have hv := (Ascend.evalu _ _).trans h.top
  have hs := Parity.marked h hG (hz.symm ▸ hxG)
  rw [spec] at hG
  have hp : 0<r := by
    rcases hr.eq_or_lt with a|a
    swap
    · exact a
    rw [←a] at hz
    have ha' : x=m := by simpa [launch,show ((0,0):Plane)=0 from rfl] using hz.symm
    obtain ⟨z,hd,hn,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨s,he'⟩ := hxG
    have hk := (show FourCycles.Loop p.field from ⟨z,hd,hn,T,hT,hper⟩).regular s
    exact (hk (by change p.field.eval (z s)=0; rw [he',ha',hv])).elim
  exact .inr ⟨hv,h.high,disk_return hG hs hv (FourCycles.Confinement.horiz p) hp (hz.symm ▸ hxG) r ⟨hp,le_rfl⟩,
    periodic_fixed hG hs hv (FourCycles.Confinement.horiz p) hp (hz.symm ▸ hxG)⟩

theorem impossible {m : Plane} (h : Strong p m) (hn : ¬Alive p) (a b : ℝ)
    (ha : Cross p m a) (hb : Cross p m b) : a=b := by
  rcases lt_trichotomy a b with he|he|he
  · exact (hn ⟨_,h,⟨⟨a,b,ha,hb,he⟩⟩⟩).elim
  · exact he
  exact (hn ⟨_,h,⟨⟨b,a,hb,ha,he⟩⟩⟩).elim

theorem Strong.sole (h : Strong p m) (hn : ¬Alive p) (hv : Cross p m r) (ht : p.R p.A≤0) :
    deriv (σ p m) r=0 := by
  by_contra hh
  obtain ⟨n,he,he'⟩ := h.ends
  have hw : model p∈U := by
    apply he.regular h.cold.ne he'.ne
    intro hr
    obtain ⟨G,Q,x,hq,hd⟩ := (Return.neutral_iff_return _).mp hr
    rcases he.surrounds hq.1 with hs|hs
    · have hq' : FourCycles.ReturnAt p.field G Q x := by rw [←spec];exact hq
      let w : Two.Neutral p := ⟨m,G,Q,x,h.high,h.zero,hs,hq',hd⟩
      obtain ⟨t,ht⟩ := w.touch
      exact hh ((impossible h hn _ _ ht.1 hv) ▸ ht.2)
    exact below h.toBay h.down ht ((Ascend.evalu _ _).trans he.bot) he.low G hs Q x (by rw [←spec];exact hq) hd
  have hi : ((field (model p)).nest m).encard=1 := by
    rw [spec]
    apply le_antisymm
    · apply (Ascend.nest_hits _ _).trans
      rw [encard_le_one_iff_subsingleton]
      exact fun a ha b hb => impossible h hn _ _ ⟨h.zero,h.high,ha.1,sub_eq_zero.mp ha.2⟩
        ⟨h.zero,h.high,hb.1,sub_eq_zero.mp hb.2⟩
    apply one_le_encard_iff_nonempty.mpr
    exact ⟨_,Ascend.strong_orbit hv.periodic h.zero (FourCycles.Confinement.horiz p) h.trace.ne hv.surrounds⟩
  exact h.cold.not_gt (Parity.upper he hw hi)

theorem nonpositive (v : Cross p m r) (ht : p.field.trace m<0)
    (hv : ∀x,Cross p m x → x=r) : ∀ᶠ x in 𝓝 r, x≤r → σ p m x≤0 := by
  have hg := FourCycles.enclosed_good v.surrounds v.zero
  have hr := disk_return v.periodic v.surrounds v.zero (FourCycles.Confinement.horiz p) v.ray.pos v.launch_mem
  obtain ⟨L,hL,h₁⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioo 0 r from Ioo_mem_nhdsGT v.ray.pos).and
    ((FourCycles.Confinement.sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [Ioi_mem_nhds hL.2] with x hx hx'
  by_contra! he
  have hc (y : ℝ) (hy : y∈Icc L x) := hr y ⟨hL.1.trans_le hy.1,hy.2.trans hx'⟩
  have hh : ContinuousOn (σ p m) (Icc L x) := fun y hy =>
    (((hc _ hy).regular v.zero).1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hz⟩ := intermediate_value_Ioo hx.le hh ⟨h₁ (hc _ (left_mem_Icc.mpr hx.le)),he⟩
  exact (hu.2.trans_le hx').ne (hv _ ⟨v.zero,v.pos,hc _ (Ioo_subset_Icc_self hu),sub_eq_zero.mp hz⟩)
end Chambers.Fence.Port