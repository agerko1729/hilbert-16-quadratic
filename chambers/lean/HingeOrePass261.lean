import HingeOreVein261
import HingeOreLift261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e q i j:ℝ} {u v:ℝ×ℝ}

theorem shoal (e:ℝ):Convex ℝ (shallow e):=by
  rintro ⟨i,j⟩ ⟨hi,hj,hc,hl⟩ ⟨u,v⟩ ⟨hu,hv,gc,gl⟩ a b ha hb ht
  refine ⟨mixed ha hb ht hi hu,mixed ha hb ht hj hv,?_,?_⟩
  · change a*j+b*v<1
    linarith only [ht,mixed ha hb ht (sub_pos.mpr hc) (sub_pos.mpr gc)]
  change e*T (a*i+b*u) (a*j+b*v)<0
  unfold T at hl gl ⊢
  linarith only [congrArg (fun x=>x*e) ht,mixed ha hb ht (neg_pos.mpr hl) (neg_pos.mpr gl)]
theorem abyss:Convex ℝ deep:=by
  rintro ⟨i,j⟩ ⟨hi,hj,hl⟩ ⟨u,v⟩ ⟨hu,hv,gl⟩ a b ha hb ht
  refine ⟨?_,mixed ha hb ht hj hv,?_⟩
  · change 1<a*i+b*u
    linarith only [ht,mixed ha hb ht (sub_pos.mpr hi) (sub_pos.mpr hu)]
  change T (a*i+b*u) (a*j+b*v)<0
  unfold T at hl gl ⊢
  linarith only [ht,mixed ha hb ht (neg_pos.mpr hl) (neg_pos.mpr gl)]
theorem connected (he:e=1 ∨ e= -1):IsPreconnected (mine e):=by
  apply lift (opening e) _ (fibers e)
  rw [projection he]
  by_cases h:e=1
  · subst e
    have he:region 1=shallow 1∪deep:=by ext; simp [region]
    rw [he]
    exact IsPreconnected.union (2,1/2) (by norm_num [shallow,T]) (by norm_num [deep,T]) (shoal _).isPreconnected abyss.isPreconnected
  have ht:region e=shallow e:=by ext;simp [region,h]
  rw [ht];exact (shoal _).isPreconnected
def Proof (e:ℝ):Prop:=∃A B D W,Open A B D W ∧ 0<e*B ∧ first A B D W<0 ∧ Reached (F A B D W)
theorem Proof.all (hh:Proof e) (he:e=1 ∨ e= -1) (h:Open A B D W) (hb:0<e*B) (ht:first A B D W<0):
    Reached (F A B D W):=by
  have hv:e^2=1:=by rcases he with rfl|rfl <;>norm_num
  obtain ⟨A',B',D',W',ha',hb',ht',hh⟩:=hh
  obtain ⟨x,hx,he'⟩:=decode hv ha' hb' ht'
  obtain ⟨y,hy,he''⟩:=decode hv h hb ht
  rw [←he''] 
  exact transfer (connected he) (operate _) (fun _ ht=>(physical hv ht).active) hx hy (he'.symm ▸ hh)
def Dark:Prop:=∀A B D W,Open A B D W→first A B D W<0→Reached (F A B D W)
theorem dark (hp:Proof 1) (hm:Proof (-1)):Dark:=by
  intro A B D W h ht
  rcases lt_trichotomy B 0 with hb|hb|hb
  · exact hm.all (.inr rfl) h (by simpa using hb) ht
  · rw [first,hb,mul_zero,add_zero] at ht
    exact ht.not_ge (mul_pos h.warm h.wide).le |>.elim
  exact hp.all (.inl rfl) h (by simpa using hb) ht

end Ore

end Chambers.Hinge
