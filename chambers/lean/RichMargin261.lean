import RichFar261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
def margin (P:Base) (r z:ℝ) := L P r*Z r (pole P (eigenRoot P z))-(1+r^2)
variable {P:Base} {r z:ℝ}
theorem cmargin (ha:0<P.a) (hs:scale P (eigenRoot P z)≠0) :
    ContinuousAt (fun v:Base×ℝ=>margin v.1 v.2 z) (P,r) := by
  have hr: ContinuousAt (fun v:Base×ℝ=>eigenRoot v.1 z) (P,r) := by
    unfold eigenRoot
    apply ContinuousAt.div
    · unfold D Base.h Base.a Base.b;fun_prop
    · unfold Base.a;fun_prop
    exact (mul_pos (by norm_num) ha).ne'
  have hc: ContinuousAt (fun v:Base×ℝ=>scale v.1 (eigenRoot v.1 z)) (P,r) := by
    unfold scale Base.a Base.h Base.d;fun_prop
  have hk:=hr.div hc hs
  have hj:ContinuousAt (fun v:Base×ℝ=>1/scale v.1 (eigenRoot v.1 z)) (P,r) := continuousAt_const.div hc hs
  unfold margin L Base.a Base.d Z pole
  fun_prop
theorem Box.safe (h:Box P r) (hz:z^2=1) : 0<margin P r z := by
  have hj:=root_value h.pos h.disc.le hz
  have hk:=scale_live h.root h.surplus h.width hj
  exact sub_pos.mpr (h.other _ (pole_eq hk hj) (pole_off hk))
theorem all_poles (ha:0<P.a) (hv:0≤D P)
    (hl:0<margin P r 1) (hu:0<margin P r (-1)) :
    ∀p,vel P.W p=0 → p.2≠0 → 1+r^2<L P r*Z r p := by
  intro p h k
  obtain ⟨j,hj,_,rfl⟩:=locate h k
  rcases root_cases ha hv hj with e|e <;>rw [e]
  · exact sub_pos.mp hl
  exact sub_pos.mp hu
namespace meets
variable (h:meets P r) (ha:0<P.a) (hd:0<P.d) (he:P.first<0)
include h ha hd he
theorem nonnegative (hz:z^2=1) : 0≤margin P r z := by
  have hs:=scale_live h.root (h.unpinch hd he) (h.width hd he) (root_value ha (h.two hd he ha).le hz)
  have hg:=cmargin (r:=r) ha hs
  have ht:Continuous (fun x:Plane=>(past P x,x.2)) := by unfold past advance; fun_prop
  have hk : ContinuousAt (fun x:Plane=>margin (past P x) x.2 z) (0,r) := by
    have h₀:=ht.tendsto (0,r)
    change Tendsto _ _ (𝓝 (past P (0,r),r)) at h₀
    rw [now] at h₀
    have hu:=hg.tendsto.comp h₀
    change Tendsto _ _ (𝓝 (margin (past P (0,r)) r z))
    rw [now]
    exact hu
  exact h.persist (F:=fun P r=>margin P r z) hk fun _ _ g=>(g.safe hz).le
theorem axis : 0<L P r := by
  refine lt_of_le_of_ne h.bound ?_
  intro e
  have hn:=h.nonnegative ha hd he (z:=1) (by norm_num)
  rw [margin,←e,zero_mul] at hn
  linarith only [hn,sq_nonneg r]
theorem sufficient (hc:0<cap P r) (hz:z^2=1) : 0<margin P r z := by
  refine lt_of_le_of_ne (h.nonnegative ha hd he hz) ?_
  intro e
  have hj:=root_value ha (h.two hd he ha).le hz
  have hk:=scale_live h.root (h.unpinch hd he) (h.width hd he) hj
  let p:=pole P (eigenRoot P z)
  have hv:=normal h.root p
  change 0=L P r*Z r p-(1+r^2) at e
  rw [show vel P.W p=0 from pole_eq hk hj,show Z r 0=0 by simp [Z],←e,mul_zero,add_zero] at hv
  have hh: 1<Z r p := by
    apply lt_of_mul_lt_mul_left _ h.bound
    unfold cap at hc
    linarith only [e,hc]
  have hp:=h.open_pressure hd he
  have ee:r=0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_right (sub_pos.mpr hh).ne')).resolve_right
    (zero_lt_one.trans hh).ne')
  rw [pressure_eq,ee,mul_zero] at hp
  linarith
theorem extend (hc:0<cap P r) : Box P r :=
  ⟨ha,hd,he,h.root,h.unpinch hd he,h.width hd he,h.axis ha hd he,hc,h.open_pressure hd he,
    all_poles ha (h.two hd he ha).le (h.sufficient ha hd he hc (by norm_num))
    (h.sufficient ha hd he hc (by norm_num)),h.two hd he ha⟩
end meets
end Chambers.Sct.Rich