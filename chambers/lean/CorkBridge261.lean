import CorkAxial261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow
def right (t:ℝ):Sheet:=((1/2,1/2),(8/5/t,5/2/t))
def left (t:ℝ):Sheet:=((1/2,-5/2/t),(-8/5/t,1/2))
def flip2 (t:ℝ):Matrix2:=((-t,0),(0,-1))
theorem rp (ht:0<t):Pushes (Rectangle.M t 1) 0 (t • (right t).F 0) (rail t):=by
  apply Binest.push_vel (Rectangle.direct ht one_pos).ne'
  intro p;ext <;>simp [Rectangle.M,act,rail,right,F,Δ,C,B,q,u,v,w,vel,hom]<;>field_simp<;>ring
theorem orient (ht:0<t):0<determinant (flip2 t):=by simpa [determinant,wedge,flip2]
theorem lp (ht:0<t):Pushes (flip2 t) 0 (t • (left t).ash) (rail (-t)):=by
  apply Binest.push_vel (orient ht).ne'
  intro p;ext <;>simp [flip2,act,rail,left,ash,reverse,reflect,F,Δ,C,B,q,u,v,w,vel,hom]<;>field_simp<;>ring
theorem clockwise (ht:t∈Ioo 0 (1/2)):(right t).Mild:=by
  have hb:1<8/5/t:=(lt_div_iff₀ ht.1).mpr (by linarith only [ht.2])
  have he:(right t).Inner:=⟨by norm_num [right,u],by norm_num [right,u],hb⟩
  have hv:=he.valid (by norm_num [right,q]) ((div_lt_div_iff_of_pos_right ht.1).mpr (show (8:ℝ)/5<5/2 by norm_num))
  have hk:(right t).B*t=5*t/4-41/20:=by unfold B right q u v w;dsimp;field_simp [ht.1.ne'];ring
  refine ⟨hv,he,.inr ⟨?_,?_⟩⟩
  · rw [atTrace,add_zero];apply mul_neg_of_pos_of_neg (sub_pos.mpr he.2.1)
    change (1+2*(1/2))*(1/2)+(right t).B<0
    apply neg_of_mul_neg_left _ ht.1.le;linarith only [hk,ht.2]
  rw [atTrace,add_zero];apply mul_neg_of_neg_of_pos (sub_neg.mpr he.2.2)
  change 0<(1+2*(1/2))*(8/5/t)+(right t).B
  apply pos_of_mul_pos_left _ ht.1.le;linarith only [hk,ht.1,div_mul_cancel₀ (8/5) ht.1.ne']
theorem counter (ht:t∈Ioo 0 (1/2)):aboard (left t):=by
  have he:(left t).Stair:=⟨(div_lt_div_iff_of_pos_right ht.1).mpr (by norm_num),div_neg_of_neg_of_pos (by norm_num) ht.1,by norm_num [left,w]⟩
  have hv:(left t).Side:=⟨he.valid (by norm_num [left,q]),he.2⟩
  have hk:(A (left t)+(left t).v)*t=5*t/8-23/40:=by unfold A B P left q u v w;dsimp;field_simp [ht.1.ne'];ring
  refine ⟨hv,neg_of_mul_neg_left (hk.trans_lt (by linarith only [ht.2])) ht.1.le,(signs hv).mpr ?_,.inl (by norm_num [left,q])⟩
  have ha:=one_div_pos.mpr (sub_pos.mpr (hv.un.trans one_pos))
  have hb:=one_div_pos.mpr (sub_pos.mpr (hv.split.1.trans one_pos))
  have hA:=pos hv
  have hh:1/(1+A (left t))<1:=(div_lt_one (by positivity)).mpr (by linarith only [hA])
  rw [V,show (left t).w=1/2 from rfl]
  linarith only [ha,hb,hh,hv.good.1.1]
theorem comes {D:Matrix2} (ht:0<t) (hd:0<determinant D) (hp:Pushes D 0 (t • g) k)
    (ha:Hopf.approaches f k):Hopf.approaches f g:=by
  have he:change (inv D) 0 (t⁻¹ • k)=g:=(change_spec _ _ _ (det_inv_pos hd).ne').unique (Lagoon.inv_push hp ht.ne')
  rw [←he];exact (ha.scale (inv_pos.mpr ht)).direct (det_inv_pos hd)
theorem common:∃ f,Dusk f ∧ reached f:=by
  obtain ⟨f,hf⟩:=ready.exists monic.1 monic.2.1
  have hc:Continuous rail:=by apply continuous_pi;intro i;fin_cases i<;>simp [rail]<;>fun_prop
  have hv:∀ᶠ t in 𝓝 (0:ℝ),Hopf.approaches f (rail t):=(hc.tendsto 0).eventually hf.near
  have he:∀ᶠ t in 𝓝 (0:ℝ),Hopf.approaches f (rail (-t)):=by
    have h:Tendsto (fun x:ℝ=> -x) (𝓝 0) (𝓝 0):=by simpa using (continuous_neg.tendsto (0:ℝ))
    exact h.eventually hv
  have ht:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (1/2):=Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t,ht,h₁,h₂⟩:=(ht.and ((hv.and he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨f,⟨_,clockwise ht,comes ht.1 (Rectangle.direct ht.1 one_pos) (rp ht.1) h₁⟩,
    _,counter ht,Node.Elliptic.related_of (comes ht.1 (orient ht.1) (lp ht.1) h₂)⟩
theorem reached.dusk (h:reached f):Dusk f:=by
  obtain ⟨k,⟨a,ha,hk⟩,hj⟩:=common
  exact ⟨a,ha,Hopf.approaches.prepend hk (h.join hj)⟩
end Sheet.Bow
end Chambers.Sct.Inlet
