import SkiesCoastWing261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Arc
open Chambers.Affine Trine Chart Wheel
variable {w:Data} (g:Arc w)
def Q (a:Plane):=a.1*a.2+1
def P (w:Data) (a:Plane):=(vel w.f a).1
def rim (b:Bool) (y:ℝ):Plane:=(g.wing b y,y)
def σ (b:Bool):ℝ:=if b then 1 else -1
def D (b:Bool) (a:Plane):=σ b*(g.wing b a.2-a.1)
def cup:Set Plane:={a|g.floorY<a.2 ∧ ∀b,0<g.D b a}
def toe:Plane:=(g.x g.dip,g.floorY)
theorem sig_sq (b:Bool):σ b^2=1:=by cases b <;>norm_num [σ]
theorem sig_neg (b:Bool):σ (!b)= -σ b:=by cases b <;>norm_num [σ]
theorem cQ:Continuous Q:=by unfold Q;fun_prop
theorem cP (w:Data):Continuous (P w):=by unfold P vel hom;fun_prop
theorem crim (b:Bool):Continuous (g.rim b):=(g.cwing b).prodMk continuous_id
theorem cD (b:Bool):Continuous (g.D b):=continuous_const.mul (((g.cwing b).comp continuous_snd).sub continuous_fst)
theorem start_rim (b:Bool):g.rim b g.floorY=g.toe:=by unfold rim toe;rw [g.start]
theorem toeQ:Q g.toe=0:=g.turn
theorem toeP:0<P w g.toe:=g.swept
theorem toe_pos:0<g.toe.2:=g.pos _
theorem meet (b:Bool) {y:ℝ} (hy:g.floorY<y):affine (g.z (g.clock b y))=g.rim b y:=
  Prod.ext rfl (g.good b hy).2
theorem face (b:Bool) {y:ℝ} (hy:g.floorY<y):0<σ b*Q (g.rim b y):=by
  rw [←g.meet b hy]
  change 0<σ b*g.v (g.clock b y)
  cases b
  · simpa [σ] using g.drop (g.good false hy).1
  simpa [σ] using g.lift (g.good true hy).1
theorem slope (b:Bool) {y:ℝ} (hy:g.floorY<y):HasDerivAt (g.wing b) (P w (g.rim b y)/Q (g.rim b y)) y:=by
  let t:=g.clock b y
  have hv:g.v t≠0:=by
    change Q (affine (g.z (g.clock b y)))≠0
    rw [g.meet b hy];exact right_ne_zero_of_mul (g.face b hy).ne'
  have he:=HasDerivAt.of_local_left_inverse (g.cclock b).continuousAt (g.dy t)
    (mul_ne_zero (g.inner _).ne' hv) (Eventually.mono (Ioi_mem_nhds hy) fun _ h=>(g.good b h).2)
  apply ((g.dx t).comp y he).congr_deriv
  rw [←g.meet b hy]
  exact mul_div_mul_left _ _ (g.inner t).ne'
theorem copen:IsOpen g.cup:=by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  filter_upwards [continuousAt_snd.eventually_const_lt ha.1,
    (g.cD true).continuousAt.eventually_const_lt (ha.2 true),(g.cD false).continuousAt.eventually_const_lt (ha.2 false)] with x hx hu hv
  exact ⟨hx,fun b=>by cases b <;>assumption⟩
theorem reach {a:Plane} (ha:a∈closure g.cup):g.floorY≤a.2 ∧ ∀b,0≤g.D b a:=by
  exact ⟨closure_minimal (fun _ h=>h.1.le) (isClosed_le continuous_const continuous_snd) ha,
    fun b=>closure_minimal (fun _ h=>(h.2 b).le) (isClosed_le continuous_const (g.cD b)) ha⟩
theorem border {a:Plane} (ha:a∈closure g.cup) (hh:a∉g.cup):
    a=g.toe ∨ ∃b,g.floorY<a.2 ∧ a=g.rim b a.2:=by
  obtain ⟨ha,hu⟩:=g.reach ha
  rcases ha.eq_or_lt with he|he
  · left;have hi:=hu true;have hj:=hu false
    simp only [D,←he,g.start] at hi hj
    simp [σ] at hi hj
    exact Prod.ext (le_antisymm hi hj) he.symm
  have ht:¬∀b,0<g.D b a:=fun h=>hh ⟨he,h⟩
  push Not at ht
  obtain ⟨b,hb⟩:=ht
  have hv:σ b≠0:=by cases b <;>norm_num [σ]
  have hi:=sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hb (hu b))).resolve_left hv)
  exact .inr ⟨b,he,Prod.ext hi.symm rfl⟩
theorem null_in {a:Plane} (ha:g.floorY<a.2) (hh:Q a=0):a∈g.cup:=by
  refine ⟨ha,fun b=>?_⟩
  apply pos_of_mul_pos_left _ (g.toe_pos.trans ha).le
  have hi:=g.face b ha
  unfold Q rim D at *
  dsimp at hi;linarith only [hi,congrArg (σ b*·) hh]
end Chambers.Skies.Median.Coast.Arc