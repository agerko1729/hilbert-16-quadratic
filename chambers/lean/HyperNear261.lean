import HyperChoose261

/-! Small chart perturbations of the transverse constant term.
The sign of an abscissa born on the vertical axis is read from
the ordinate and the sign of that constant. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart
variable {f g : Coeff} {p q : Plane}

theorem near_join (h : f ∈ U) : ∀ᶠ g in 𝓝 f, JoinedIn U f g := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp open_U f h
  filter_upwards [Metric.ball_mem_nhds _ hr] with g hg
  have hf := Metric.mem_ball_self (x:=f) hr
  exact (((convex_ball f r).isPathConnected ⟨_,hf⟩).joinedIn _ hf _ hg).mono hsub

theorem vacancy (h : JoinedIn U f g) (hv : Wheel.NoOrbit f) : Wheel.NoOrbit g :=
  (noOrbit_eq (f:=⟨f,h.source_mem⟩) (g:=⟨g,h.target_mem⟩) (Node.component_of_joined h)).mp hv

theorem near_pair (h : f ∈ U) (hp : Pair f p q) (S T : Set Plane) (hs : S ∈ 𝓝 p) (ht : T ∈ 𝓝 q) :
    ∀ᶠ g in 𝓝 f, ∃ p' ∈ S, ∃ q' ∈ T, Pair g p' q' := by
  obtain ⟨b,hb,he⟩ := mark_branches h
  have hp' : p ∈ marks f := ⟨hp.source.1,hp.source.2.1⟩
  have hq' : q ∈ marks f := ⟨hp.sink.1,hp.sink.2.1⟩
  have hm (z : Plane) (hz : z ∈ marks f) : Tendsto (b z) (𝓝 f) (𝓝 z) :=
    by simpa only [(hb _ hz).start] using (hb _ hz).continuous.tendsto
  have hu (z : Plane) (hz : z ∈ marks f) : Tendsto (fun g => tr g (b z g)) (𝓝 f) (𝓝 (tr f z)) := by
    have hc : Continuous (fun v : Coeff × Plane => tr v.1 v.2) := by unfold tr; fun_prop
    exact (hc.tendsto (f,z)).comp (tendsto_id.prodMk_nhds (hm _ hz))
  filter_upwards [he,(hm _ hp').eventually hs,(hm _ hq').eventually ht,
    (hu _ hp').eventually (eventually_gt_nhds hp.source.2.2),
    (hu _ hq').eventually (eventually_lt_nhds hp.sink.2.2),open_U.eventually_mem h] with g he hs ht hx hy hg
  refine ⟨b p g,hs,b q g,ht,⟨(he.1 hp').1,(he.1 hp').2,hx⟩,⟨(he.1 hq').1,(he.1 hq').2,hy⟩,?_⟩
  intro v hv hn hm
  rcases lt_or_gt_of_ne (simple_of_mem hg v hv) with hd|hd
  · exact hd
  obtain ⟨z,hz,rfl⟩ := he.2.2 ⟨hv,hd⟩
  rcases hp.positive hz.1 hz.2.le with rfl|rfl
  · exact (hn rfl).elim
  exact (hm rfl).elim

def lift (f : Coeff) (a : ℝ) := rect (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) a

theorem lift_form (h : Form f) (a : ℝ) : Form (lift f a) := (rect_form ..).mpr h.2

theorem lift_id (h : Rect f) : lift f (f 6) = f := by
  obtain ⟨a,b,c,d,e⟩ := h
  funext i; fin_cases i <;> simp [lift,rect,a,b,c,d,e]

theorem lift_cont (f : Coeff) : Continuous (lift f) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [lift,rect] <;> fun_prop

theorem pick (h : f ∈ U) (hc : Form f) (hp : Pair f p q) (ha : f 6 = 0)
    (S T : Set Plane) (hs : S ∈ 𝓝 p) (ht : T ∈ 𝓝 q) (b : ℝ) (hb : b ≠ 0) :
    ∃ g, JoinedIn U f g ∧ Form g ∧ g 3 = f 3 ∧ 0 < b*g 6 ∧ ∃ p' ∈ S, ∃ q' ∈ T, Pair g p' q' := by
  have hF : Continuous (fun t : ℝ => lift f (b*t)) := (lift_cont f).comp (by fun_prop)
  have he : Tendsto (fun t : ℝ => lift f (b*t)) (𝓝[>] 0) (𝓝 f) := by
    have he := hF.tendsto 0
    rw [mul_zero,←ha,lift_id hc.1] at he
    simpa only [ha] using he.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨t,ht,hj,hs⟩ := (eventually_mem_nhdsWithin.and (he.eventually ((near_join h).and
    (near_pair h hp S T hs ht)))).exists
  exact ⟨_,hj,lift_form hc _,rfl,by change 0 < b*(b*t); rw [←mul_assoc]; exact mul_pos (mul_self_pos.mpr hb) ht,hs⟩

theorem reduce (h : f ∈ U) (h₃ : angularTag f = 3) (hp : Pair f p q) :
    ∃ g, JoinedIn U f g ∧ Form g ∧ g 6 ≠ 0 ∧ ∃ p' q', Pair g p' q' := by
  have hl : leadingTag f ≠ -2 := by
    obtain ⟨ha,hb⟩ := Zeros.profile_index h
    rw [hp.sources,hp.sinks,ncard_singleton,ncard_singleton] at ha hb
    omega
  obtain ⟨M,u,_,hm,hj⟩ := Chart.normalize h h₃ hl
  have hc := Chart.form h h₃ hl
  have hd := hp.push hm
  by_cases hz : transform f 6 = 0
  · obtain ⟨g,ht,hs,_,hn,p,_,q,_,hp⟩ := pick hj.target_mem hc hd hz univ univ univ_mem univ_mem 1 one_ne_zero
    exact ⟨g,hj.trans ht,hs,right_ne_zero_of_mul hn.ne',p,q,hp⟩
  exact ⟨_,hj,hc,hz,_,_,hd⟩

end Chambers.Duet.Hyper
