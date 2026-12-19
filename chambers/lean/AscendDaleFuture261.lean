import AscendDaleWeight261
import AscendDaleReturn261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {v : Space} {n : ℝ}

theorem floor_rate (n : ℝ) : ∃ C, ∀ v∈disk, v∈u.inside → -u.dlog n v≤C := by
  obtain ⟨M,_,hM⟩ := u.term_bound
  let f := fun v : Space => -((1+p.q)*v.1.1-M*v.1.2+(1-p.A+p.q*off p)*v.2-n*radial (model p) v)
  have hc : Continuous f := by unfold f radial hom;fun_prop
  obtain ⟨B,hB⟩ := disk_compact.bddAbove_image hc.continuousOn
  refine ⟨B,fun v hv hs => le_trans ?_ (hB (mem_image_of_mem _ hv))⟩
  have ht := mul_le_mul_of_nonneg_right ((abs_le.mp (hM _ hs.2.1)).1) (u.inside_cap hs).1.le
  unfold dlog drift f
  linarith only [ht]

theorem growth (hw : v.2=0) (hy : 0≤v.1.2) (hr : -u.limitRate n v<0) :
    ∃ (U : Set Space) (d : ℝ), IsOpen U ∧ v∈U ∧ d<0 ∧ ∀ w∈U, w∈u.inside → -u.dlog n w≤d := by
  obtain ⟨d,hd,hd'⟩ := exists_between hr
  have hv : Tendsto id (𝓝[u.inside] v) (𝓝 v) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : ∀ᶠ w in 𝓝[u.inside] v, 0<(id w).2 ∧ 0<(affine (id w)).2 :=
    eventually_mem_nhdsWithin.mono fun _ h => ⟨h.1,h.2.1⟩
  have hh := (u.boundary_rate hv hw hy h).neg.eventually (gt_mem_nhds hd)
  obtain ⟨U,ho,hU,hs⟩ := mem_nhdsWithin.mp hh
  exact ⟨U,d,ho,hU,hd',fun w hw hw' => (hs ⟨hw,hw'⟩).le⟩

theorem final_growth (hf : (Limit.fixed (model p)).Finite) (hw : Upweight u n)
    (x : ℝ → Space) (hx : Solution ((-1:ℝ) • model p) x) (hc : ∀ t, x t∈closure u.inside) (h₀ : x 0∉u.inside) :
    ∃ (U : Set Space) (a d : ℝ), IsOpen U ∧ d<0 ∧ 0≤a ∧
      (∀ t, a≤t → x t∈U) ∧ (∀ v∈U, v∈u.inside → -u.dlog n v≤d) := by
  obtain ⟨v,hv,hy,ht,hz⟩ : ∃ v : Space, v.2=0 ∧ 0≤v.1.2 ∧ -u.limitRate n v<0 ∧ Tendsto x atTop (𝓝 v) := by
    rcases u.boundary_start hf hx hc h₀ with ht|ht
    · exact ⟨west,rfl,le_rfl,neg_neg_of_pos (u.growth_rates hw).1,ht⟩
    exact ⟨u.b,u.north.pole,u.north.upper.le,neg_neg_of_pos (u.growth_rates hw).2,ht⟩
  obtain ⟨U,d,ho,he,hd,hW⟩ := u.growth hv hy ht
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hz.eventually (ho.mem_nhds he))
  exact ⟨U,max 0 r,d,ho,hd,le_max_left _ _,fun t ht => hr t ((le_max_right _ _).trans ht),hW⟩

variable {z : ℝ → Space}
def future (z : ℝ → Space) := closure (z '' Ici 0)
theorem future_subset (hz : Solution (model p) z) : future z⊆disk :=
  closure_minimal (by rintro _ ⟨t,_,rfl⟩;exact hz.mem t) disk_compact.isClosed
theorem compact_future (hz : Solution (model p) z) : IsCompact (future z) :=
  disk_compact.of_isClosed_subset isClosed_closure (future_subset hz)

theorem trapped_future (hf : (Limit.fixed (model p)).Finite) (ht : 0<p.θ)
    (hz : Trajectory (model p) z) (h₀ : z 0∈u.inside) : future z⊆u.inside := by
  obtain ⟨n,hn⟩ := u.weight_up ht
  obtain ⟨C,hC⟩ := u.floor_rate n
  have hs := u.remains hz h₀
  have hd (t : ℝ) := u.log_rate hz n t (hs t).1 (hs t).2.1 (hs t).2.2
  let w := fun t=>z (-t)
  let D := fun v=> -u.dlog n v
  have hw (t : ℝ) : HasDerivAt (u.barrier n ∘ w) (D (w t)) t := by
    simpa only [w,D,Function.comp_def,mul_neg_one] using (hd (-t)).comp t (hasDerivAt_neg t)
  obtain ⟨m,hm⟩ := Ascend.backwards_min (D:=D) (Limit.reverse_solution hz.solution)
    (fun t =>hs (-t)) (fun _ h => u.barrier_cont h)
    hw (fun t => hC _ (hz.mem (-t)) (hs (-t))) (u.final_growth hf hn)
  have hh : z '' Ici 0⊆u.level n m := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hz.mem t,hs t,by simpa only [neg_neg] using hm (-t) (neg_nonpos.mpr ht)⟩
  exact fun v hv => u.away hn.high (closure_mono hh hv)

end Chambers.Bautin.Sky.Flight
