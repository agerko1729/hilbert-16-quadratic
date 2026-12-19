import InletShape261

/-! The three remaining reciprocal ordinates, counted as
    distinct finite equilibria, recover the coefficients. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Rectangle
variable {q b c d u v w : ℝ}
def R (q b c d t:ℝ):Coeff:=![0,1+t,-1-t-d,q,b+t,c,0,1,-1,0,1,0]
def Pole (f:Coeff) (x:ℝ):=x≠0 ∧ x≠1 ∧ vel f (Sheet.point x)=0
theorem station (he:vel (R q b c d t) p=0) (hn:p≠0):
    Pole (R q b c d t) (1-p.1) ∧ Sheet.point (1-p.1)=p:=by
  have hv:=congrArg Prod.snd he
  simp [R,vel,hom] at hv
  have hd:(1-p.1)*(1+p.2)=1:=by linarith only [hv]
  have hx:=left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hy:Sheet.point (1-p.1)=p:=by
    refine Prod.ext (by simp [Sheet.point]) ?_
    change 1/(1-p.1)-1=p.2
    rw [sub_eq_iff_eq_add,div_eq_iff hx];linarith only [hd]
  refine ⟨⟨hx,?_,by rwa [hy]⟩,hy⟩
  intro hr
  rw [hr] at hy
  apply hn;change p=(0,0);simpa [Sheet.point] using hy.symm
theorem sorted (h:Pole f u) (k:Pole f v) (l:Pole f w)
    (ha:u≠v) (hb:u≠w) (hc:v≠w):∃ x y z,x<y ∧ y<z ∧ Pole f x ∧ Pole f y ∧ Pole f z:=by
  rcases lt_or_gt_of_ne ha with h₁|h₁
  · rcases lt_or_gt_of_ne hc with h₂|h₂
    · exact ⟨_,_,_,h₁,h₂,h,k,l⟩
    rcases lt_or_gt_of_ne hb with h₃|h₃
    · exact ⟨_,_,_,h₃,h₂,h,l,k⟩
    exact ⟨_,_,_,h₃,h₁,l,h,k⟩
  rcases lt_or_gt_of_ne hb with h₂|h₂
  · exact ⟨_,_,_,h₁,h₂,k,h,l⟩
  rcases lt_or_gt_of_ne hc with h₃|h₃
  · exact ⟨_,_,_,h₃,h₂,k,l,h⟩
  exact ⟨_,_,_,h₃,h₁,l,k,h⟩
theorem ordinates (he:f=R q b c d t) (hf:(zeros f).ncard=4):
    ∃ x y z,x<y ∧ y<z ∧ Pole f x ∧ Pole f y ∧ Pole f z:=by
  subst f
  let f:=R q b c d t
  have hh:{0}⊆zeros f:=singleton_subset_iff.mpr (by simp [zeros,f,R,vel,hom])
  change (zeros f).ncard=4 at hf
  have hr:(zeros f \ {0}).ncard=3:=by rw [ncard_sdiff hh,ncard_singleton,hf]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩:=ncard_eq_three.mp hr
  have ha (p:Plane) (hp:p∈({a,b,c}:Set Plane)):=station (he.symm.subset hp).1 (he.symm.subset hp).2
  obtain ⟨h₁,h₁'⟩:=ha a (by simp)
  obtain ⟨h₂,h₂'⟩:=ha b (by simp)
  obtain ⟨h₃,h₃'⟩:=ha c (by simp)
  exact sorted h₁ h₂ h₃ (fun h=>hab (by rw [←h₁',h,h₂'])) (fun h=>hac (by rw [←h₁',h,h₃']))
    (fun h=>hbc (by rw [←h₂',h,h₃']))
theorem difference (a:Sheet) (hx:x∈a.poles) (h:Pole (R a.q b c d t) x):
    (1-x)*((b-a.B)*x+(c-a.C))-(d-a.Δ)*x=0:=by
  have he:=a.at_point t h.1
  rw [(a.prod_eq _).mpr hx,mul_zero,zero_div] at he
  have ht:vel (R a.q b c d t) (Sheet.point x)=vel (a.F t) (Sheet.point x):=h.2.2.trans he.symm
  have hl:=congrArg Prod.fst ht
  simp [R,Sheet.F,vel,hom,Sheet.point] at hl
  field_simp [h.1] at hl
  have hd:(1-x)*((1-x)*((b-a.B)*x+(c-a.C))-(d-a.Δ)*x)=0:=by linear_combination hl
  exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h.2.1.symm)
private theorem null (h₁:u<v) (h₂:v<w)
    (hu:(1-u)*(b*u+c)-d*u=0) (hv:(1-v)*(b*v+c)-d*v=0) (hw:(1-w)*(b*w+c)-d*w=0):
    b=0 ∧ c=0 ∧ d=0:=by
  have sec (x y:ℝ) (h:x<y) (hx:(1-x)*(b*x+c)-d*x=0) (hy:(1-y)*(b*y+c)-d*y=0):b*(1-x-y)-c-d=0:=by
    have he:(x-y)*(b*(1-x-y)-c-d)=0:=by linear_combination hx - hy
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h.ne)
  have ha:=sec _ _ h₁ hu hv
  have hb:=sec _ _ h₂ hv hw
  have he:b*(w-u)=0:=by linarith only [ha,hb]
  have hq: b=0:=(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (h₁.trans h₂).ne')
  have hr:c=0:=by rw [hq] at ha hu;linear_combination hu - u*ha
  exact ⟨hq,hr,by rw [hq,hr] at ha;linarith only [ha]⟩
theorem sheet (h₁:q∈Ioo 0 1) (h₂:0<c) (h₃:0<d) (hf:(zeros (R q b c d t)).ncard=4):
    ∃a:Sheet,a.Valid ∧ a.F t=R q b c d t:=by
  obtain ⟨x,y,z,hx,hy,ha,hb,hc⟩:=ordinates rfl hf
  let a:Sheet:=((q,x),(y,z))
  have hd:=null hx hy
    (difference a (by simp [Sheet.poles,a,Sheet.u]) ha)
    (difference a (by simp [Sheet.poles,a,Sheet.v]) hb)
    (difference a (by simp [Sheet.poles,a,Sheet.w]) hc)
  simp only [sub_eq_zero] at hd
  refine ⟨a,⟨h₁,hx,hy,h₂.trans_eq hd.2.1,h₃.trans_eq hd.2.2⟩,?_⟩
  rw [hd.1,hd.2.1,hd.2.2];rfl
end Rectangle

end Chambers.Sct.Inlet
