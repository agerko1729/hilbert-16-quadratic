import SctJumpPressure261

/-! A simultaneous pressure direction that opens
    every neutral contact to the one-cycle side.
    It increases the main damping parameter. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Ascend.Motion
open Confinement (horiz)
variable {a : Site→Plane} {v : Site} {x y : ℝ}
theorem Frame.finite (h : Frame v a) (hx : Hit a v x) : {y | Unit a v y}.Finite:=by
  have hh:=Ascend.hit_count (h.good hx) (horiz _) h.tr_neg.ne
  apply (Set.finite_of_encard_le_coe (hh.trans ((theorem_1_1 _).1 _))).subset
  exact fun _ h=>⟨h.1.ray,sub_eq_zero.mpr h.1.fix⟩

theorem middle {A B : Set ℝ} (ha : A.Finite) (hb : B.Finite)
    (hc : ∀ x∈A,∀ y∈B,x<y) : ∃ t,(∀ x∈A,x<t) ∧ ∀ y∈B,t<y:=by
  rcases A.eq_empty_or_nonempty with rfl|h
  · obtain ⟨b,hb⟩:=hb.bddBelow
    exact ⟨b-1,by simp,fun y hy=>(sub_one_lt b).trans_le (hb hy)⟩
  rcases B.eq_empty_or_nonempty with rfl|k
  · obtain ⟨b,hb⟩:=ha.bddAbove
    exact ⟨b+1,fun y hy=>(hb hy).trans_lt (lt_add_one b),by simp⟩
  obtain ⟨b,hb₁,hb₂⟩:=hb.isCompact.exists_isLeast k
  obtain ⟨a,ha₁,ha₂⟩:=ha.isCompact.exists_isGreatest h
  obtain ⟨c,h₁,h₂⟩:=exists_between (hc a ha₁ b hb₁)
  exact ⟨c,fun _ h=>(ha₂ h).trans_lt h₁,fun _ k=>h₂.trans_le (hb₂ k)⟩

def Cuts (a : Site→Plane) (v : Site) (x k : ℝ) :=
  (∀ y,Unit a v y → y<x → k<score a v y) ∧ (∀ y,Unit a v y → x<y → score a v y<k)
theorem Frame.cut (h : Frame v a) (hp : (decode v).admissible) (hx : Hit a v x) : ∃ k,Cuts a v x k:=by
  let A:=score a v '' ({y | Unit a v y}∩Ioi x)
  let B:=score a v '' ({y | Unit a v y}∩Iio x)
  have hu:=h.finite hx
  obtain ⟨c,h₁,h₂⟩:=middle (A:=A) (B:=B) ((hu.inter_of_left _).image _) ((hu.inter_of_left _).image _) (by
    rintro _ ⟨r,⟨hr,hr'⟩,rfl⟩ _ ⟨s,⟨hs,hs'⟩,rfl⟩
    exact h.order hp hs hr (lt_trans hs' hr'))
  exact ⟨c,fun y h k=>h₂ _ ⟨y,⟨h,k⟩,rfl⟩,fun y h k=>h₁ _ ⟨y,⟨h,k⟩,rfl⟩⟩
def tune (v : Site) (k : ℝ):Node:= -Y v+k • B
theorem tune_zero (v : Site) (k : ℝ) : (tune v k).1=0:=by simp [tune,Y,B]
theorem tune_gain {k : ℝ} (h : Frame v a) (hp : (decode v).admissible) (u : Unit a v y) :
    col (D a) (tune v k) (y,v)=(k-score a v y)*col (D a) B (y,v):=by
  have hm:=(h.response hp u).1
  rw [sub_mul,score,div_mul_cancel₀ _ hm.ne']
  unfold tune col
  rw [map_add,map_neg,map_smul,smul_eq_mul];ring
theorem pivot_gain (k : Pivot a v x) (hp : (decode v).admissible) (u : Unit a v x) :
    0<Q (D a) (x,v) (tune v (score a v x)) rad:=by
  have ht:=(k.frame.response hp u).2 (k.flat u.2)
  rw [Q_symm (k.frame.at_hit k.hit)]
  unfold tune Q;rw [map_add,map_neg,map_smul,smul_eq_mul]
  unfold Q at ht;linarith only [ht]
structure Guide (a : Site→Plane) (v : Site) (x : ℝ) where
  path : Node×ℝ→Node
  velocity : Node
  space : velocity.1=0
  smooth : AnalyticAt ℝ path ((x,v),0)
  starts : ∀ᶠ y in 𝓝 (x,v),path (y,0)=y
  move : HasDerivAt (fun t=>path ((x,v),t)) velocity 0
  left : ∀ y,Unit a v y → y<x → col (D a) velocity (y,v)<0
  right : ∀ y,Unit a v y → x<y → 0<col (D a) velocity (y,v)
  slope : Unit a v x → 0<Q (D a) (x,v) velocity rad
  hold : Unit a v x → ∀ᶠ z in 𝓝 ((x,v),0),D a (z.1.1,(path z).2)=D a z.1

def Rising (v : Site) (r : Node×ℝ→Node) := ∀ z,(r z).2.1=z.1.2.1 ∧
  (r z).2.2.1=z.1.2.2.1-z.2*(decode v).direction.A
theorem Pivot.guide (k : Pivot a v x) (hp : (decode v).admissible) :
    ∃ g : Guide a v x,Rising v g.path:=by
  have ha:=k.frame.at_hit k.hit
  have hl (c) (hc : Cuts a v x c) (y) (u : Unit a v y) (hy : y<x) :
      col (D a) (tune v c) (y,v)<0:=by
    rw [tune_gain k.frame hp u]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (hc.1 _ u hy)) (k.frame.response hp u).1
  have hr (c) (hc : Cuts a v x c) (y) (u : Unit a v y) (hy : x<y) :
      0<col (D a) (tune v c) (y,v):=by
    rw [tune_gain k.frame hp u]
    exact mul_pos (sub_pos.mpr (hc.2 _ u hy)) (k.frame.response hp u).1
  by_cases he : Unit a v x
  · have hb:=(k.frame.response hp he).1.ne'
    let c:=score a v x
    have hc : Cuts a v x c:=⟨fun _ u h=>k.frame.order hp u he h,fun _ u h=>k.frame.order hp he u h⟩
    obtain ⟨g⟩:=Ascend.Motion.fix ha (tune v c) B hb
    have hh : col (D a) (tune v c) (x,v)=0:=by rw [tune_gain k.frame hp he,sub_self,zero_mul]
    have ht:=g.velocity ha hb
    rw [hh,zero_div,zero_smul,sub_zero] at ht
    have hu : ∀ z,(g.path z).1=z.1.1:=by
      intro z;simp [Fix.path,travel,tune_zero,B]
    refine ⟨⟨g.path,_,tune_zero v c,g.smooth,g.begins,ht,hl c hc,hr c hc,fun _=>pivot_gain k hp he,?_⟩,?_⟩
    · intro _
      filter_upwards [g.level] with z hz
      rw [←hu z,Prod.mk.eta];exact hz
    intro z;change (g.path z).2.1=_ ∧ (g.path z).2.2.1=_
    simp [Fix.path,travel,tune,Y,B,Ascend.Y,sub_eq_add_neg]
  obtain ⟨c,hc⟩:=k.frame.cut hp k.hit
  let p : Node×ℝ→Node:=fun z=>z.1+z.2 • tune v c
  have hs : AnalyticAt ℝ p ((x,v),0):=by apply ContDiffAt.analyticAt;unfold p;fun_prop
  have hz : ∀ᶠ y in 𝓝 (x,v),p (y,0)=y:=Eventually.of_forall fun _=>by simp [p]
  have hd : HasDerivAt (fun t=>p ((x,v),t)) (tune v c) 0:=by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const (tune v c)).const_add (x,v)
  refine ⟨⟨p,_,tune_zero v c,hs,hz,hd,hl c hc,hr c hc,fun h=>(he h).elim,fun h=>(he h).elim⟩,?_⟩
  intro z;change (p z).2.1=_ ∧ (p z).2.2.1=_
  simp [p,tune,Y,B,Ascend.Y,sub_eq_add_neg]
end Chambers.Sct.Jump
