import HoldRescale261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel
open Node.Elliptic (Related)
variable {a:Twin.Pair} {P:Base} {e t:ℝ} {f:Coeff}
def state (f:Coeff) (P:Base) := Rich.pool P ∧ ¬Cut.FreeWall P ∧ Related f (reverse P.W)
theorem passage (h:Twin.Branch.Survivor a e) (ht:t∈Ioc (-a.β) e):JoinedIn U (a.form e) (a.form t):=by
  apply JoinedIn.symm
  apply Twin.interval a.cont ht.2
  intro x hx
  rcases hx.2.eq_or_lt with rfl|hx'
  · exact h.launch.regular
  apply h.launch.step h.simple x
  have hp : 0<tr (a.form x) (1,0) := by rw [a.rate];linarith only [ht.1,hx.1]
  have hq : 0<tr (a.form x) (-1,0) := by rw [a.rate];linarith only [ht.1,hx.1,h.side]
  exact ⟨hx',hp,mul_pos hq (a.source h.trace (by norm_num))⟩

theorem linked.obstructs (hl:linked a (reverse P.W)) (h:Twin.Branch.Survivor a e) : ¬Cut.FreeWall P := by
  obtain ⟨A,u,c,hc,hd,hp,hu⟩:=hl
  obtain ⟨G,hg,hs⟩:=h.periodic
  have hv: (field (c • a.form (-a.β))).PeriodicOrbit G:=by
    have he:=(clockChange _ c hc.ne').periodic hg
    change (field (c • a.form (-a.β))).PeriodicOrbit (id '' G) at he
    rwa [image_id] at he
  have hm:=hu.conjugacy.periodic hv
  have hh:=FourCycles.Conjugacy.surrounds_map hu.conjugacy.map hs
  obtain ⟨hj,_⟩:=flip_orbit hm hh
  rw [reverse_twice] at hj
  obtain ⟨z,T,hz,_⟩:=Lift.of_periodic hj
  exact fun h=>h.1.no_orbit _ _ hz

theorem linked.shows (hl:linked a f) (h:Twin.Branch.Survivor a e):
    ∃ᶠ k in 𝓝 f,k∈Hopf.plus ∧ JoinedIn U (a.form e) k:=by
  obtain ⟨A,u,c,hc,hd,hp,hu⟩:=hl
  let g:=fun t=>change A u (c • a.form t)
  have ht:Continuous g:=change_cont continuous_const continuous_const
    ((continuous_const (y:=c)).smul a.cont) (fun _=>hd.ne')
  have hv:g (-a.β)=f:=(change_spec _ _ _ hd.ne').unique hu
  have hs:Tendsto g (𝓝[>] (-a.β)) (𝓝 f):= hv ▸ (ht.tendsto _).mono_left nhdsWithin_le_nhds
  have hj:∀ᶠ t in 𝓝[>] (-a.β),g t∈Hopf.plus ∧ JoinedIn U (a.form e) (g t):=by
    filter_upwards [show ∀ᶠ t in 𝓝[>] (-a.β),t∈Ioo (-a.β) e from Ioo_mem_nhdsGT h.deadline] with t ht
    have ha:=passage h ⟨ht.1,ht.2.le⟩
    have hb:=ha.trans (joined_scale ha.target_mem hc)
    have hg:Pushes A u (c • a.form t) (g t):=change_spec _ _ _ hd.ne'
    refine ⟨⟨?_,?_⟩,hb.trans (hg.joined hd hb.target_mem)⟩
    · rw [←hp,hg.forward,vel,smul_hom,show hom (a.form t) (1,0) 1=0 from a.root h.launch.sign,smul_zero,act_zero,hp]
    rw [←hp,(hg.eigenvalues _).1,smul_tr,a.rate]
    exact mul_pos hc (by linarith only [ht.1])
  exact hs.frequently hj.frequently

theorem start (h:Twin.Branch.Survivor a e): ∃P,state (a.form e) P := by
  obtain ⟨v,c,d,hv,_,hc,hd,he⟩:=h.prime
  obtain ⟨w⟩:=Rich.build hv
  have hs:=w.box hv
  have hm:=apex hs
  have hu:=link_from w hv hc hd he
  have hp:=hu.held (h.launch.held h.deadline.le (Twin.Branch.zero_rate a).ge)
  have ht:=hm.traced hp.pressed
  obtain ⟨g,hg⟩:=ht.germ hm.rotor.base hm.trace hm.inf
  obtain ⟨k,⟨hk,hj⟩,hb⟩:=((hu.shows h).and_eventually hg).exists
  exact ⟨w.P,⟨_,hs⟩,hu.obstructs h,hg.prepend (hj.trans (hb hk hj.target_mem).symm)⟩
end Chambers.Sct.Hold