import DeltaBay261
import ReefBridge261
import CrestRemaining261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
open Chambers.Affine
open Lens (Meets)
open FourCycles (Params DoubleParams)
open Corners (Loaded clockwise)
variable {f g:Coeff}
def First (f:Coeff):Prop:=∃ (p:Params) (m:Plane),Ascend.LeastSide p ∧
    Loaded 2 (Bautin.model p) m ∧ p.field.trace m<0 ∧ JoinedIn U f (-Bautin.model p)
def Second (f:Coeff):Prop:=Meets (reflect f) .low
def Third (f:Coeff):Prop:=Meets (reflect f) .left ∨ Meets (-f) .right
def Rest (f:Coeff):=Second f ∨ Third f
def AccessO:Prop:=∀ (p:Params) (m:Plane),Ascend.LeastSide p →
    Loaded 2 (Bautin.model p) m → 0<p.field.trace m → Rest (reflect (Bautin.model p))
def AccessP:Prop:=∀ (p:DoubleParams) (m:Plane),p.SmallRegion →
    Loaded 2 (model p) m → Rest (clockwise (model p) m)
theorem First.join (h:First f) (k:First g):JoinedIn U f g:=by
  obtain ⟨p,m,hp,hm,ht,hs⟩:=h
  obtain ⟨q,n,hq,hn,hu,hj⟩:=k
  exact hs.trans ((Ascend.Basin.flipped_path _ (Jetty.negative_sink_pair hp hq hm hn ht hu)).trans hj.symm)
theorem Second.join (h:Second f) (k:Second g):JoinedIn U f g:=by
  simpa only [reflect_twice] using Ascend.reflected_path _ (Meets.join h k)
theorem Third.join (h:Third f) (k:Third g):JoinedIn U f g:=by
  rcases h with h|h <;> rcases k with k|k
  · simpa only [reflect_twice] using Ascend.reflected_path _ (h.join k)
  · simpa only [reflect_twice,neg_neg] using Tie.connect h k
  · simpa only [reflect_twice,neg_neg] using (Tie.connect k h).symm
  simpa only [neg_neg] using Ascend.Basin.flipped_path _ (h.join k)
theorem Rest.prepend (h:Rest g) (k:JoinedIn U f g):Rest f:=by
  rcases h with h|h|h
  · exact .inl (Meets.prepend h (Ascend.reflected_path _ k))
  · exact .inr (.inl (h.prepend (Ascend.reflected_path _ k)))
  exact .inr (.inr (h.prepend (Ascend.Basin.flipped_path _ k)))
def named (a:Coeff→Prop):Set Last.Row:={x|a x.val}
theorem classify (ho:AccessO) (hp:AccessP):Last.sector 2 1 3⊆named First ∪ (named Second ∪ named Third):=by
  intro x hx
  obtain ⟨g,he,hg⟩:=Corners.enter hx (by decide)
  rcases he with ⟨p,m,h,hm,rfl⟩|⟨p,m,h,hm,rfl⟩
  · have ht:tr (Bautin.model p) m=p.field.trace m:=(field_trace ..).symm
    rcases hm.trace.lt_or_gt with hs|hs
    · rw [clockwise,if_neg hs.not_gt] at hg
      exact .inl ⟨p,m,h,hm,ht ▸ hs,hg⟩
    rw [clockwise,if_pos hs] at hg
    exact .inr ((ho p m h hm (ht ▸ hs)).prepend hg)
  exact .inr ((hp p m h hm).prepend hg)
theorem remaining (ho:AccessO) (hp:AccessP):Last.tally 2 1 3≤3:=by
  have hh (a:Coeff→Prop) (h:∀f g,a f → a g → JoinedIn U f g):(ConnectedComponents.mk '' named a).encard≤1:=by
    rw [encard_le_one_iff_subsingleton]
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    exact Sct.row_component (h _ _ hr hs)
  apply (encard_mono (image_mono (classify ho hp))).trans
  rw [image_union,image_union,show (3:ℕ∞)=1+(1+1) by norm_num]
  exact (encard_union_le ..).trans (add_le_add (hh First (fun _ _=>First.join))
    ((encard_union_le ..).trans (add_le_add (hh Second (fun _ _=>Second.join)) (hh Third (fun _ _=>Third.join)))))
end Chambers.Rock.Reef