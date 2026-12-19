import CorkCross261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
def deck (a:Sheet) (d:ℝ):Tool:=⟨0,1+d*a.u,1+d,0,1⟩
def sail (a:Sheet) (r d:ℝ):=(deck a d).view a r
def pulse (a:Sheet) (r d:ℝ):=(r-rad a+(r-a.u)*d)/(1+d*a.u)
def arc (a:Sheet) (r d:ℝ):=reverse ((sail a r d).F (pulse a r d))
variable {a:Sheet} {r d:ℝ}
theorem duration_small (h:a.Side) (hd:d<duration a):0<1+d*a.u:=by
  have he:d*(-a.u)<1:=(lt_div_iff₀ (neg_pos.mpr h.un)).mp hd
  linarith only [he]
theorem belong (h:a.Side) (hd:d∈Ico 0 (duration a)):(deck a d).Law a r d 0:=by
  have hb:=duration_small h hd.2
  have hc:=add_pos_of_pos_of_nonneg one_pos hd.1
  have hi(v:ℝ)(hv:v<0):(deck a d).shell v<0:=by
    simpa [Tool.shell,Tool.N,deck] using div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hv hc) hb
  refine ⟨h,hb,hc,one_pos,by simp [Tool.N,deck],by simp [Tool.N,deck],by simp [Tool.N,deck],
    by simpa [Tool.Q,Tool.N,deck] using h.good.1.2,hi _ h.un,hi _ (bound h).2.1,?_⟩
  intro p
  simp [Tool.left,Tool.right,Tool.speed,deck,terms,sc];ring
theorem watched (h:a.Side) (hd:d<duration a):tr (seek a r d 0) 0=(deck a d).speed*pulse a r d:=by
  rw [(center ..).2.2]
  simp only [Tool.speed,deck,one_mul,pulse,mul_div_cancel₀ _ (duration_small h hd).ne']
  rfl
theorem flatten (h:a.Side) (hd:d<duration a):ContinuousAt (sail a r) d:=by
  have hb:1+d*a.u≠0:=(duration_small h hd).ne'
  unfold sail Tool.view Tool.Q Tool.shell Tool.L Tool.N deck make neg posi discr
  dsimp;simp only [zero_mul,one_mul,add_zero,div_one,zero_add]
  fun_prop
theorem inward (h:a.Side) (hd:d<duration a):ContinuousAt (arc a r) d:=by
  have hh:ContinuousAt (pulse a r) d:=by unfold pulse;fun_prop (disch:=exact (duration_small h hd).ne')
  exact reverse_cont.continuousAt.comp (Sheet.cont.continuousAt.comp ((flatten h hd).prodMk hh))
theorem cruise (a:Sheet) (r:ℝ):Continuous (port a r):=by
  apply reverse_cont.comp;apply continuous_pi;intro i;fin_cases i <;>simp [seek]<;>fun_prop
theorem launch (h:a.Side) (hd:d∈Ico 0 (duration a)):Pushes (reverseA (deck a d).mat) 0 ((deck a d).speed • arc a r d) (port a r d):=by
  have he (s:ℝ) (g:Coeff):reverse (s • g)=s • reverse g:=by
    ext i;fin_cases i <;>simp [reverse,reflect]
  have ht:=reverse_push ((belong (r:=r) h hd).fixed (watched h hd.2))
  rw [he] at ht;exact ht
theorem bridge (h:a.Side) (hd:d∈Ico 0 (duration a)) (hu:port a r d∈U):JoinedIn U (port a r d) (arc a r d):=by
  have hg:=belong (r:=r) h hd
  have he:=launch (r:=r) h hd
  have hh:=he.regular.mp hu
  have hv:0<determinant (reverseA (deck a d).mat):=by rw [reverse_det];exact hg.orient
  simpa only [inv_smul_smul₀ hg.fast.ne'] using (he.joined hv hh).symm.trans (joined_scale hh (inv_pos.mpr hg.fast))
theorem inside_arc (h:Crew a r) (hd:d∈Ico 0 (duration a)) (hv:d<endAt a r):arc a r d∈Hopf.plus:=by
  refine ⟨(Hold.reverse_base _).mpr ((sail a r d).mark _).1,?_⟩
  rw [arc,reverse_tr,((sail a r d).mark _).2.1,neg_pos]
  have he:=h.trace hv
  rw [port,reverse_tr,neg_pos,watched h.side hd.2] at he
  exact neg_of_mul_neg_right he (belong (r:=r) h.side hd).fast.le
end Sheet.Bowing
end Chambers.Sct.Inlet
