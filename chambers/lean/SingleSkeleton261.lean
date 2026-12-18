import SingleDark261
import SingleMain261
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Node.Elliptic (Testable direct_tags)
variable {a : Pair} {e t i b : ℝ} {p : Plane}
private theorem hi : (1:ℝ)^2=1 := by norm_num
structure Skeleton (a : Pair) : Prop where
  good : a.Good
  cross : 0<a.cross
  delta : Chambers.delta (a.form 0)≠0

theorem Skeleton.inf (h : a.Skeleton) (e : ℝ) :
    ¬badInfinity (a.form e) ∧ leadingTag (a.form e)=0 := by
  obtain ⟨hl,hr⟩ := a.vacant_degree h.good h.cross e
  exact ⟨infinity_regular hr ((a.delta_eq 0 e).trans_ne h.delta),hl⟩

theorem Skeleton.simple (h : a.Skeleton) (e : ℝ) : SimpleZeros (a.form e) := by
  rintro ⟨x,y⟩ hp
  by_cases hy : y=0
  · subst y;exact (a.regular_axis h.good (a.axis h.good hp rfl)).ne'
  exact (a.saddle h.good h.cross hp hy).ne

theorem Skeleton.marks (h : a.Skeleton) (hp : vel (a.form e) p=0)
    (hd : 0<det (a.form e) p) : p=(1,0) ∨ p=(-1,0) := by
  obtain ⟨x,y⟩ := p
  have hy : y=0 := by
    by_contra hn
    exact (a.saddle h.good h.cross hp hn).not_ge hd.le
  subst y
  rcases sq_eq_one_iff.mp (a.axis h.good hp rfl) with he|he
  · exact .inl (Prod.ext he rfl)
  exact .inr (Prod.ext he rfl)

theorem Skeleton.two (h : a.Skeleton) (hi : i^2=1) (hp : vel (a.form e) p=0)
    (hd : 0<det (a.form e) p) : p=(i,0) ∨ p=(-i,0) := by
  rcases sq_eq_one_iff.mp hi with rfl|rfl
  · exact h.marks hp hd
  simpa only [neg_neg] using (h.marks hp hd).symm

theorem Skeleton.ahead (h : a.Skeleton) (hi : i^2=1)
    (ha : Safe (a.form t) (i,0)) (hb : Node.Focus (jac (a.form t) (-i,0)) → Safe (a.form t) (-i,0)) :
    ¬circuit (a.form t) := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨hq,hl⟩ := h.inf t
  obtain ⟨p,K,hz,hf,hk,hh⟩ := anchored_network (N.interior hq (by omega)) (h.simple t) hq (a.root hi)
    (a.regular_axis h.good hi)
  have hd : 0<det (a.form t) p := by
    rw [Node.Focus,trace_jac,determinant_jac] at hf
    linarith only [hf,sq_nonneg (tr (a.form t) p)]
  rcases h.two hi hz hd with rfl|rfl
  · exact ha _ hk hh
  exact hb hf _ hk hh

theorem Skeleton.located (h : a.Skeleton) (hi : i^2=1) (hb : ¬Tests.At (a.form t) (-i,0))
    (G : Set Plane) (hG : (field (a.form t)).PeriodicOrbit G) :
    FourCycles.Surrounds G (i,0) := by
  obtain ⟨p,⟨hz,hd⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_eval] at hz
  rw [field_trace,field_det] at hd
  have ha : 0<det (a.form t) p := by linarith only [hd,sq_nonneg (tr (a.form t) p)]
  rcases h.two hi hz ha with rfl|rfl
  · exact hs
  exact (hb ⟨hz,ha,.inr ⟨G,hG,hs⟩⟩).elim

theorem Skeleton.trace (h : a.Skeleton) (hi : i^2=1)
    (ha : 0≤tr (a.form t) (i,0)) (hb : 0≤b*tr (a.form t) (-i,0)) (hc : b≠0)
    (ht : TraceWall.Fair (a.form t)) : a.ride i t∈TraceWall.locus 1 b := by
  have hj : (-i)^2=1 := by rwa [neg_sq]
  change TraceWall.Wall (a.form t) (i,0) (-i,0) 1 b
  refine ⟨h.simple _,(h.inf _).1,ht,
    ⟨a.root hi,by simpa using ha,a.regular_axis h.good hi,one_ne_zero⟩,
    ⟨a.root hj,hb,a.regular_axis h.good hj,hc⟩,?_,fun _ hh => h.two hi hh.1 hh.2.1⟩
  intro he
  have hz : i= -i := congrArg Prod.fst he
  rw [show i=0 by linarith only [hz]] at hi;norm_num at hi

def Light (a : Pair) := a.Skeleton ∧ angularTag (a.form 0)=1 ∧ 0<a.β ∧ a.quantity<0 ∧
  Hopf.Clean (a.form (-a.β)) (1,0)

theorem Light.inside (h : a.Light) : a.ride 1 (-a.β)∈mixed := by
  obtain ⟨hr,_,hv,hn,h⟩ := h
  apply hr.trace (by norm_num) h.trace.ge (by rw [rate];linarith only [hv]) (by norm_num)
  apply TraceWall.fair h.simple h.infinite (by rintro ⟨z,T,hz,_⟩;exact h.no_orbit _ _ hz) h.nocircuit
  intro p hp
  rw [h.only _ hp.1 hp.2.1 hp.2.2]
  exact hn.ne

theorem Skeleton.pure_test (h : a.Skeleton) (ha : angularTag (a.form 0)=1)
    (hb : 0<a.β) (hf : a.quantity<0) (ho : Absent (a.form (-a.β)) (-1,0))
    (hv : Testable (a.atMark 1 (-a.β))) : a.Light := by
  let e := -a.β
  have ht : tr (a.form e) (1,0)=0 := by simp [rate,e]
  have hc := a.frame hi e
  have hd := a.regular_axis (e:=e) h.good hi
  have hr := rotates h.good hi le_rfl ht.ge (by rw [ht];linarith only [hd])
  have hs := h.simple e
  obtain ⟨he,hl⟩ := h.inf e
  obtain ⟨hg,hw⟩ := direct_tags hc he (by rw [direct];exact zero_lt_one)
  have hm := mark_index h.good hi e
  have hn (K) (hk : Guard (a.atMark 1 e) K) : False :=
    hv.no_wall hk (simple_push hc hs) hm ((mark_trace hi e).trans ht) (Frames.transport hc he)
      (hg.symm.trans hl) (hw.symm.trans ((a.angle_static e 0).trans ha)) (by rw [first_at];exact hf)
  refine ⟨h,ha,hb,hf,a.root hi,hd,ht,hs,he,?_,?_,?_⟩
  · apply h.ahead hi _ ho.safe
    apply Safe.pull hc
    rw [base hi]
    exact fun K hK _ => hn K (hK.guard hr hm)
  · intro z T hz
    have hG := hz.projects
    have hS := h.located hi ho.none _ hG
    have hu := FourCycles.Conjugacy.surrounds_map hc.conjugacy.map hS
    change FourCycles.Surrounds _ (act (reflect 1) (1,0)+(-1,0)) at hu
    rw [base hi] at hu
    exact hn _ (periodic_guard hr hm (hc.conjugacy.periodic hG) hu)
  intro p hp hd he
  rcases h.marks hp hd with hp|hp
  · exact hp
  rw [hp,rate] at he
  linarith only [he,hb]

theorem Skeleton.confined (h : a.Skeleton) (ha : angularTag (a.form 0)=1)
    (hb : 0<a.β) (hf : a.quantity<0) (ho : Absent (a.form (-a.β)) (-1,0))
    (hv : AlignMark.descends (a.form (-a.β)) (1,0)) : a.Light := by
  apply h.pure_test ha hb hf ho
  let e := -a.β
  have ht : tr (a.form e) (1,0)=0 := by simp [rate,e]
  have hc := a.frame hi e
  have hd := a.regular_axis (e:=e) h.good hi
  have hr := rotates h.good hi le_rfl ht.ge (by rw [ht];linarith only [hd])
  have hm := mark_index h.good hi e

  have hh := hv.push hc (by rw [direct];exact zero_lt_one)
  rw [base hi] at hh
  exact Node.Elliptic.descends_test hh (fun q hq _ => hr.rot q hq) (simple_push hc (h.simple e))
    hr.base (Frames.transport hc (h.inf e).1)
end Chambers.Twin.Pair