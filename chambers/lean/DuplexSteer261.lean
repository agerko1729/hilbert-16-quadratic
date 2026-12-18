import DuplexUsable261
import DuplexMeet261
import HyperNear261

/-! Avoid zero parameter and second-order endpoints without
leaving the given strong component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine
open Node.Elliptic (Usable)
variable {a : Pair} {e : ℝ}

def steer (a : Pair) (t : ℝ) := {a with β:=a.β+t}
def quantity (a : Pair) := Hopf.first (a.form (-a.β)) (1,0)
theorem steer_zero (a : Pair) : a.steer 0=a := by simp [steer]
theorem steer_cont (a : Pair) (e : ℝ) : Continuous (fun t => (a.steer t).form e) := by
  apply continuous_pi;intro i;fin_cases i <;> simp [form,steer] <;> fun_prop

theorem RailData.slope_first (h : a.RailData) (hf : a.quantity=0) :
    ∃ d : ℝ,d≠0 ∧ ∀ t, (a.steer t).quantity=d*t := by
  obtain ⟨v,k,A,b,r,V,hv,hk,hA,he⟩ := Branch.scale_parameters h.good
  have hp := (zero_lt_one.trans hA).ne'
  have hb : b≠0 := by intro hz;exact h.skew (by simp [he,Branch.P,hz])
  have ha (t : ℝ) : a.steer t=Branch.P v k A b (r-t/(v*k)) V := by
    rw [he]
    unfold steer Branch.P
    congr 1;field_simp;ring
  have hr (t : ℝ) : (a.steer t).quantity=(v*k)^2*Branch.L A b (r-t/(v*k)) V := by
    rw [ha]
    unfold quantity
    rw [show -(Branch.P v k A b (r-t/(v*k)) V).β=v*k*(r-t/(v*k)) by simp [Branch.P]]
    exact Branch.first hv hk hp
  have hh : Branch.L A b r V=0 := by
    have hu := hr 0
    rw [steer_zero,hf,zero_div,sub_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left (pow_ne_zero _ (mul_pos hv hk).ne')
  have hn : 1+V≠0 := by
    intro he
    unfold Branch.L at hh
    rw [he,mul_zero,zero_add] at hh
    linarith only [(mul_eq_zero.mp hh).resolve_right hb,hA,he]
  refine ⟨-v*k*(1+V),mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hv.ne') hk.ne') hn,?_⟩
  intro t
  rw [hr t]
  unfold Branch.L at hh ⊢
  field_simp
  linear_combination v*k*hh

theorem Rider.steer_near (h : a.Rider e 1) (hu : Usable (a.form e)) (he : |a.β|<e) :
    ∀ᶠ t in 𝓝 (0:ℝ),(a.steer t).Rider e 1 ∧ Usable ((a.steer t).form e) ∧
      |(a.steer t).β|<e ∧ JoinedIn U (a.form e) ((a.steer t).form e) := by
  have hc : Tendsto (fun t => (a.steer t).form e) (𝓝 0) (𝓝 (a.form e)) := by
    simpa only [steer_zero] using (a.steer_cont e).tendsto 0
  have hb : Continuous (fun t => |(a.steer t).β|) := by unfold steer;fun_prop
  have hm : |(a.steer 0).β|<e := by rwa [steer_zero]
  have hn (i : ℝ) (hi : i^2=1) : ∀ᶠ t in 𝓝 (0:ℝ),sizes ((a.steer t).form e) (i,0)=sizes (a.form e) (i,0) := by
    filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually (Capture.mark_constant h.regular (a.root hi))]
      with t ht
    exact ht ((a.steer t).root hi)
  filter_upwards [hc.eventually (Duet.Hyper.near_join h.regular),hc.eventually hu.near,hb.continuousAt.eventually_lt_const hm,
    hn 1 h.sign,hn (-1) (by norm_num)] with t hj hv ht hp hq
  let c := a.steer t
  have hk : c.Good := h.good
  have hL := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans (h.toRailData.inf e).2
  have hx : c.RailData := ⟨hk,h.skew,c.good_degree hk (regular_of_mem hj.target_mem) hL,
    (c.delta_eq e 0).trans_ne (delta_ne_zero hj.target_mem)⟩
  exact ⟨⟨hx,h.sign,hj.target_mem,c.source ht h.sign,by rw [occupied_iff,hp,←occupied_iff];exact h.cycle,
    by rw [hp];exact h.alone,by rw [occupied_iff,hq,←occupied_iff];exact h.vacant⟩,hv,ht,hj⟩
end Chambers.Twin.Pair