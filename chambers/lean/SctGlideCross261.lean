import SctGlideSide261

/-! A transported detuning meets the later interior
    by the intermediate value theorem on a graph
    over the right-hand slope interval. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel Chambers.Affine
variable {P E : Base} {V : Plane→Plane} {K S : Set Plane}

theorem Cover.intersects (h : Cover V S) (hg : Guard P.W K) (hk : (1,0)∈rim K)
    (hv : vertical P (V (1,0))) :
    ∀ᶠ q in 𝓝 (stage E),0<q.1.2 → FieldGap (fresh P q) → ∀ d>0,∀ H,
      Guard (bias (fresh P q).W d) H → RegularRim (bias (fresh P q).W d) H →
      ∃ p∈rim H,(h.step q.1.2).R p∈inner K := by
  have he : ∀ᶠ q in 𝓝 (stage E),∀ x∈S,reachesAxis P V K q x :=
    h.compact.eventually_forall_of_forall_eventually fun x _=>h.axis hg hk hv x
  filter_upwards [he] with q he ht hf d hd H hH hR
  by_contra! hn
  let L:=liftMap V q.1.2
  have H₀ (p : Plane) (hp : p∈rim H) (hx : 0<p.1) :
      (p.2=p.1 → 0<(L p).2) ∧ (p.2= -p.1 → (L p).2<0) ∧ (L p).2≠0 := by
    by_cases hh : p∈S
    · exact he p hh ht hx (slant hf hd hH hp) (hn _ hp)
    have hl : L p=p:=by simp [L,liftMap,h.outside _ hh]
    rw [hl]
    refine ⟨fun e=>e.symm ▸ hx,fun e=>e.symm ▸ neg_neg_of_pos hx,fun hy=>?_⟩
    have ha:=(hH.moving hp).resolve_right (hR _ hp)
    rw [bias_spin,spin_form,hy,zero_mul,add_zero] at ha
    have ht:=sub_pos.mp (pos_of_mul_pos_right ha (sq_nonneg _))
    apply hn _ hp
    change L p∈inner K
    rw [hl,show p=p.1 • ((1,0):Plane) by ext <;> simp [hy]]
    exact rim_inner hk ⟨hx.le,ht⟩
  let B : Wheel.Face:=⟨(1,0),by simp⟩
  let F:=B.boundary hH
  have hx (u : ℝ) : F u=(B.radius hH u,B.radius hH u*u) := by
    simp [F,Wheel.Face.boundary,Wheel.Face.point,Wheel.Face.dir,Wheel.Face.M,act,perp,B]
  have hy (u : ℝ) := H₀ (F u) (B.mem hH u) (by rw [hx];exact B.pos hH _)
  let T:=fun x=>(L (F x)).2
  have ha : 0<T 1:=(hy 1).1 (by simp [hx])
  have hb : T (-1)<0:=(hy (-1)).2.1 (by simp [hx])
  have hc : Continuous T:=((h.step q.1.2).contR.comp (B.continuous_boundary hH)).snd
  obtain ⟨s,_,hs⟩:=intermediate_value_Icc (by norm_num : (-1:ℝ)≤1) hc.continuousOn ⟨hb.le,ha.le⟩
  exact (hy s).2.2 hs

end Chambers.Sct.Cut

namespace Chambers.Wheel.Deform
open Chambers.Affine Lift
open Node.Elliptic (Sole)
variable {L : Deform} {p : Plane} {f g : Coeff} {K H : Set Plane} {d : ℝ}

theorem conflicts (h : ∀ u∈Ioo 0 (2*d),L.outside f g K u)
    (hg : Guard g K) (hd : 0<d) (hf : Guard (bias f (2*d)) H) (he : RegularRim (bias f (2*d)) H)
    (hp : p∈rim H) (hs : L.R p ∈ inner K) (hr : Rotor f) (ht : 0<tr (bias f d) 0)
    (hv : Sole (bias f d)) (hl : LeadingRegular (bias f d)) :
    ∀ᶠ v in 𝓝 (0:Plane),¬noPair (tilt (bias f d) v) := by
  have hc : Tendsto (tilt (bias f d)) (𝓝 (0:Plane)) (𝓝 (bias f d)) := by
    simpa only [tilt_base] using (tilt_cont (bias f d)).tendsto 0
  filter_upwards [tilt_bound hd (L.proper _ hg.compact_inner),tilt_bound hd hf.compact_inner,
    hc.eventually ((nearby hl hv.simple hv.2.1).and (hv.near hl))] with v h₁ h₂ h₃
  let k := tilt (bias f d) v
  have hD (x : Plane) (hx : x∈L.disk K) : ∃ u∈Ioo 0 (2*d),vel k x=vel (bias f u) x := by
    obtain ⟨ha,hb⟩:=abs_lt.mp (h₁ x hx)
    refine ⟨d+slope v x,⟨by linarith only [ha],by linarith only [hb]⟩,?_⟩
    rw [show k=tilt (bias f d) v from rfl,tilt_vel,bias_vel,bias_vel,add_smul,add_assoc]
  have hE : L.exits k g K := by
    intro x hx
    obtain ⟨u,hu,ha⟩:=hD x (Guard.rim_closure hx)
    rw [ha];exact (h u hu).1 x hx
  have hP : L.pushes k K := by
    intro x hx
    obtain ⟨u,hu,ha⟩:=hD x hx
    rw [ha];exact (h u hu).2 x hx
  have hi : Out (bias f (2*d)) k H := by
    intro x hx
    refine ⟨d-slope v x,sub_pos.mpr (abs_lt.mp (h₂ x hx)).2,?_⟩
    rw [show k=tilt (bias f d) v from rfl,tilt_vel,bias_vel,bias_vel]
    module
  have hs' := (hr.biased d).tilted v
  have hu := hi.enters hf he
  obtain ⟨G,hG,hG',ha⟩ := hf.pull_orbit hs' hu (hi.pull hf he) ((tilt_trace _ _).symm ▸ ht) h₃.1.2 h₃.1.1
  have hx : 0 < spin k p := by
    rw [show k=tilt (bias f d) v from rfl,tilt_spin,bias_spin,←bias_spin f (2*d)]
    exact (hf.moving hp).resolve_right (he _ hp)
  obtain ⟨J,hJ,hJ',hb⟩ := push_orbit hg hs' (h₃.2 hs'.base) hf hE hP hu h₃.1.1
    hs (fun h => inner_ne h hp.1) hx
  intro hn
  have hq := hn ⟨hG,ha⟩ ⟨hJ,hb⟩
  rw [←hq] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))
end Chambers.Wheel.Deform
