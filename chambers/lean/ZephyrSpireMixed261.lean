import AscendDaleClose261
import AscendDuneBraidBend261
import ZephyrStop261
import ZephyrSpire261

/-! In the presence of a mixed circuit the return at a nonpositive
inner contact bends strictly downward. The actual separatrix bounds
the upper ray by Dale.turns, even if no nearby circuit exists. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Tidepool
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom (rising rising₂)
open Basin (Area)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p:Params} {m:Chambers.Plane} {x y:ℝ}
local notation "Δ" => Duets.D

lemma two_window (w:Sun p) (h:Area p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0)
    (ht:p.field.trace m<0) (hy:Cross p m y):∃L R,Neutral (Δ p m) L R x ∧ ZeroAt (Δ p m) L R y ∧
      ¬FourCountingMultiplicity (Δ p m) L R:=by
  have hh:Cross p m (max x y):=by rcases le_total x y with he|he <;>simp only [max_eq_right he,max_eq_left he] <;>assumption
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩:=sink_window hh ht (lt_min hx.ray.pos hy.ray.pos) min_le_max
  have hu : ∀ x∈Icc L R,HasRay p.field m x:=fun x hx=>hret x ⟨hL.trans_le hx.1,hx.2⟩
  have hv:=Braid.admissible w h hx ht hd.le
  have hm:p.field.attractingFocus m:=⟨enclosed_good hx.surrounds hx.zero,ht⟩
  refine ⟨L,R,⟨⟨⟨hl.trans_le (min_le_left ..),(le_max_left ..).trans_lt hr⟩,sub_eq_zero.mpr hx.fix⟩,hd⟩,
    ⟨⟨hl.trans_le (min_le_right ..),(le_max_right ..).trans_lt hr⟩,sub_eq_zero.mpr hy.fix⟩,?_⟩
  exact sink_bound (.inl hv) hm hx.pos hu hleft hright
    (fun _ k=>sink_cubic hv (Braid.ordinary w) hm hx.pos (hu _ (Ioo_subset_Icc_self k.1.1.1)) k)
theorem unique_neutral (w:Sun p) (h:Area p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0)
    (ht:p.field.trace m<0) (hy:Cross p m y) (he:deriv (Δ p m) y=0):y=x:=by
  obtain ⟨L,R,h₁,h₂,h₃⟩:=two_window w h hx hd ht hy
  by_contra hn;apply h₃;right;right;left
  rcases lt_or_gt_of_ne hn with hi|hi
  · exact ⟨_,_,hi,⟨h₂,he⟩,h₁⟩
  exact ⟨_,_,hi,h₁,⟨h₂,he⟩⟩
lemma bend_nonpos (hx:Cross p m x) (hd:deriv (Δ p m) x=0) (hl:LowFold p m x):
    iteratedDeriv 2 (Δ p m) x≤0:=by
  have ha:AnalyticAt ℝ (Δ p m) x:=(hx.ray.regular hx.zero).1.sub analyticAt_id
  have he:Δ p m x=0:=sub_eq_zero.mpr hx.fix
  by_contra! hh
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hh
  have ht:∀ᶠt in 𝓝 x,AnalyticAt ℝ (Δ p m) t ∧ 0<deriv (deriv (Δ p m)) t:=
    ha.eventually_analyticAt.and (ha.deriv.deriv.continuousAt.eventually_const_lt hh)
  obtain ⟨r,s,hr,hg⟩:=mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨y,hy,hy'⟩:=exists_between (max_lt hr.1 hx.ray.pos)
  have hk {z:ℝ} (hz:z∈Icc y x):=hg ⟨((le_max_left ..).trans_lt hy).trans_le hz.1,hz.2.trans_lt hr.2⟩
  obtain ⟨a,ha,hf⟩:=Spire.mean (fun _ h=>(hk h).1.differentiableAt) hy'
  obtain ⟨b,hb,hu⟩:=Spire.mean (fun _ h=>(hk ⟨ha.1.le.trans h.1,h.2⟩).1.deriv.differentiableAt) ha.2
  have hm:=mul_pos (hk ⟨(ha.1.trans hb.1).le,hb.2.le⟩).2 (sub_pos.mpr ha.2)
  have hn:deriv (Δ p m) a<0:=by linarith only [hd,hu,hm]
  linarith only [he,hl y ((le_max_right ..).trans_lt hy) hy',hf,mul_neg_of_neg_of_pos hn (sub_pos.mpr hy')]
lemma mixed_front (w:Good p) (h:Area p) (hc:circuit (model p)):Nonempty (Flight p):=
  (w.toSun.emits w.pure hc).resolve_right (fun u=>Wing.impossible u.some w.toSun.flip.range (Braid.back w.toSun h))
theorem mixed_falls (w:Good p) (h:Area p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0)
    (ht:p.field.trace m<0) (hc:circuit (model p)) (hl:LowFold p m x):iteratedDeriv 2 (Δ p m) x<0:=by
  refine (bend_nonpos hx hd hl).lt_of_ne ?_
  intro hi
  obtain ⟨u⟩:=mixed_front w h hc
  have hk:=Braid.bay w.toSun h hx.pos hx.zero
  have hD:Dale p m:=⟨h.theta,hx.pos,hx.zero,hk.positive,hk.unique⟩
  have hf:=Limit.simple_finite_fixed (fun a ha=>(w.pure a ha).ne') w.toSun.infinity
  have ha:AnalyticAt ℝ (Δ p m) x:=(hx.ray.regular hx.zero).1.sub analyticAt_id
  have h₀:Δ p m x=0:=sub_eq_zero.mpr hx.fix
  have h₂:Triple (Δ p m) 0 (x+1) x:=⟨⟨⟨⟨hx.ray.pos,lt_add_one _⟩,h₀⟩,hd⟩,hi⟩
  have h₃:=sink_cubic (Braid.admissible w.toSun h hx ht hd.le) (Braid.ordinary w.toSun)
    ⟨enclosed_good hx.surrounds hx.zero,ht⟩ hx.pos hx.ray h₂
  have hg:∀ᶠy in 𝓝[>] x,0<Δ p m y:=by
    rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hi
    rw [show 3=2+1 from rfl,iteratedDeriv_succ'] at h₃
    exact Arch.Arc.Loom.rising ha.continuousAt h₀ (rising₂ ha.deriv hd hi h₃)
  obtain ⟨y,hy,hr,_⟩:=hD.turns hf hx u hg
  obtain ⟨L,R,h₁,h₂,h₃⟩:=two_window w.toSun h hx hd ht hr
  apply h₃;right;right;right;left
  exact ⟨_,_,hy.ne,⟨h₁,hi⟩,h₂⟩
end Chambers.Ascend.Dune.Zephyr.Tidepool
